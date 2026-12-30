"""Contents of the course, and the helpers that its notebooks share."""

import ast
import sys
from html import escape
from textwrap import dedent

import icosa as ic
import marimo as mo
from marimo._runtime.context import get_context

CHAPTERS = [
    ("sets", "Sets"),
    ("relations", "Relations"),
    ("programs", "Modelling a program"),
    ("dependences", "Dependences"),
    ("transformations", "Loop transformations"),
    ("scheduling", "Scheduling a program"),
    ("solvers", "Inside the scheduler"),
    ("projection", "Projection and bounds"),
    ("counting", "Functions and counting"),
    ("memory", "Memory"),
    ("footprints", "Footprints and communication"),
    ("code", "Code generation"),
    ("costs", "Choosing a schedule by cost"),
]

# marimo reports the mode "edit" for these pages too, although they have no editor.
_EXPORTED = sys.platform == "emscripten"
_NOTHING = object()


def _code():
    """Return the calling cell's source, with its last call replaced by the first argument."""
    context = get_context()
    source = context.graph.cells[context.cell_id].code
    call = ast.parse(source).body[-1].value
    lines = source.splitlines()[: call.lineno - 1]
    if call.args:
        value = ast.get_source_segment(source, call.args[0], padded=True)
        lines.append(_standalone(dedent(value)))
    return "\n".join(lines).strip()


def _standalone(expression):
    """Add parentheses if the line breaks of an expression need them."""
    try:
        if len(ast.parse(expression).body) == 1:
            return expression
    except SyntaxError:
        pass
    return f"({expression})"


def _result(value):
    if isinstance(value, (ic.Figure, mo.Html)):
        return mo.as_html(value)
    shown = value if isinstance(value, str) else repr(value)
    if isinstance(value, (ic.Set, ic.Relation)):
        shown = shown.replace("; ", ";\n  ")
    return mo.Html(
        '<pre class="result" style="margin:-0.5rem 0 0;padding:0 0.8rem;'
        f'font-size:0.8rem;white-space:pre-wrap">{escape(shown)}</pre>'
    )


def _cell(value):
    parts = [mo.md(f"```python\n{_code()}\n```")]
    if value is not _NOTHING:
        parts.append(_result(value))
    return mo.vstack(parts, gap=0)


def show(value=_NOTHING):
    """Show a value, below the code of its cell unless the editor already shows the code."""
    if mo.app_meta().mode == "edit" and not _EXPORTED:
        return None if value is _NOTHING else _result(value)
    return _cell(value)


def solution(value, why):
    """Fold the code, the value and the reasoning of an exercise."""
    return mo.accordion({"Solution": mo.vstack([_cell(value), mo.md(why)], gap=0)})


def filename(number):
    """Return the name of a notebook without its suffix. The first one has number 1."""
    return f"{number:02}_{CHAPTERS[number - 1][0]}"


def navigation(number):
    """Link the previous and the next notebook."""
    pattern = "./{}.html" if _EXPORTED else "?file={}.py"

    def link(target, text):
        if not 1 <= target <= len(CHAPTERS):
            return "<span></span>"
        href = pattern.format(filename(target))
        return f'<a href="{href}" target="_self">{text.format(CHAPTERS[target - 1][1])}</a>'

    return mo.Html(
        '<nav style="display:flex;justify-content:space-between">'
        f"{link(number - 1, '← {}')}{link(number + 1, '{} →')}</nav>"
    )
