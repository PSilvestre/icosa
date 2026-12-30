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
    program = ast.parse(source)
    last = ast.Module([], [])
    if program.body and isinstance(program.body[-1], ast.Expr):
        last = ast.Expression(program.body.pop().value)
    with redirect_stdout(text), redirect_stderr(text):
        exec(compile(program, "playground.py", "exec"), scope)
        if isinstance(last, ast.Expression):
            value = eval(compile(last, "playground.py", "eval"), scope)
            if value is not None:
                show(value)
    return {"text": text.getvalue(), "figures": figures}
