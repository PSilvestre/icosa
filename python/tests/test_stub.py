import ast
import inspect
import unittest
from pathlib import Path

import icosa

FUNCTIONS = (ast.FunctionDef, ast.AsyncFunctionDef)


def statements(body):
    """The statements of a stub, including those under a platform check."""
    for node in body:
        if isinstance(node, ast.If):
            yield from statements(node.body)
        else:
            yield node


def declared_signature(function):
    a = function.args
    positional = [*a.posonlyargs, *a.args]
    required = len(positional) - len(a.defaults)
    values = [inspect.Parameter.empty] * required + [ast.literal_eval(d) for d in a.defaults]
    result = [(p.arg, value) for p, value in zip(positional, values)]
    if a.vararg:
        result.append(("*" + a.vararg.arg, inspect.Parameter.empty))
    for p, default in zip(a.kwonlyargs, a.kw_defaults):
        value = inspect.Parameter.empty if default is None else ast.literal_eval(default)
        result.append((p.arg, value))
    if a.kwarg:
        result.append(("**" + a.kwarg.arg, inspect.Parameter.empty))
    return [(name, value) for name, value in result if name not in ("self", "cls")]


def actual_signature(value):
    stars = {inspect.Parameter.VAR_POSITIONAL: "*", inspect.Parameter.VAR_KEYWORD: "**"}
    parameters = inspect.signature(value).parameters.values()
    named = [(stars.get(p.kind, "") + p.name, p.default) for p in parameters]
    return [(name, value) for name, value in named if name not in ("self", "cls")]


def public(names):
    return {name for name in names if not name.startswith("_")}


class Stub(unittest.TestCase):
    def setUp(self):
        path = Path(__file__).resolve().parents[1] / "icosa.pyi"
        nodes = list(statements(ast.parse(path.read_text()).body))
        self.classes = [
            node
            for node in nodes
            if isinstance(node, ast.ClassDef) and (node.name == "_Tuples" or node.name[0] != "_")
        ]
        self.functions = [node for node in nodes if isinstance(node, FUNCTIONS)]

    def test_the_module_and_the_stub_have_the_same_names(self):
        stubbed = {node.name for node in (*self.classes, *self.functions)}
        exported = {name for name, value in vars(icosa).items() if not inspect.ismodule(value)}
        self.assertEqual(public(stubbed), public(exported))
        for node in self.classes:
            with self.subTest(name=node.name):
                actual = getattr(icosa, node.name)
                if issubclass(actual, BaseException):
                    self.assertEqual(actual.__base__.__name__, ast.unparse(node.bases[0]))
                    continue
                members = {m.name for m in statements(node.body) if isinstance(m, FUNCTIONS)}
                self.assertEqual(public(members), public(vars(actual)))
                for name in members:
                    self.assertTrue(hasattr(actual, name), name)

    def test_signatures_agree(self):
        pairs = [(node.name, node, getattr(icosa, node.name)) for node in self.functions]
        for node in self.classes:
            actual = getattr(icosa, node.name)
            for member in statements(node.body):
                if not isinstance(member, FUNCTIONS):
                    continue
                marks = {ast.unparse(mark) for mark in member.decorator_list}
                if marks & {"property", "overload"}:
                    continue
                if member.name == "__init__":
                    pairs.append((node.name, member, actual))
                elif member.name[0] != "_":
                    value = getattr(actual, member.name)
                    pairs.append((f"{node.name}.{member.name}", member, value))
        for name, node, value in pairs:
            with self.subTest(name=name):
                self.assertEqual(declared_signature(node), actual_signature(value))

    def test_every_public_member_has_a_docstring(self):
        self.assertTrue(icosa.__doc__)
        for node in (*self.classes, *self.functions):
            actual = getattr(icosa, node.name)
            with self.subTest(name=node.name):
                self.assertTrue(actual.__doc__)
            if isinstance(node, ast.ClassDef) and not issubclass(actual, BaseException):
                for name in public(vars(actual)):
                    with self.subTest(name=f"{node.name}.{name}"):
                        self.assertTrue(getattr(actual, name).__doc__)


if __name__ == "__main__":
    unittest.main()
