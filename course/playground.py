"""Run a program from the website's editor and collect its text and figures."""

import ast
import io
from contextlib import redirect_stderr, redirect_stdout

import icosa as ic


def execute(source):
    """Run a program. Show the value of a final expression, as a notebook does."""
    text = io.StringIO()
    figures = []

    def show(value):
        if isinstance(value, ic.Figure):
            figures.append(value.svg())
        else:
            print(value)

    scope = {"ic": ic, "show": show}
    program = compile(source, "playground.py", "exec", ast.PyCF_ONLY_AST)
    last = None
    if program.body and isinstance(program.body[-1], ast.Expr):
        last = program.body.pop().value
    with redirect_stdout(text), redirect_stderr(text):
        exec(compile(program, "playground.py", "exec"), scope)
        if last is not None:
            value = eval(compile(ast.Expression(last), "playground.py", "eval"), scope)
            if value is not None:
                show(value)
    return {"text": text.getvalue(), "figures": figures}
