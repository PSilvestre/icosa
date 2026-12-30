"""Show code with its result and fold solutions."""

import ast
from html import escape

import icosa as ic
import marimo as mo
from marimo._runtime.context import get_context

_NOTHING = object()


def _code():
    """Return the calling cell's source, with its last call replaced by the first argument."""
    context = get_context()
    source = context.graph.cells[context.cell_id].code
    call = ast.parse(source).body[-1].value
    lines = source.splitlines()[: call.lineno - 1]
    if call.args:
        value = ast.get_source_segment(source, call.args[0])
        lines.append(f"({value})" if "\n" in value else value)
    return "\n".join(lines).strip()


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
    if mo.app_meta().mode == "edit":
        return None if value is _NOTHING else _result(value)
    return _cell(value)


def solution(value, why):
    """Fold the code, the value and the reasoning of an exercise."""
    return mo.accordion({"Solution": mo.vstack([_cell(value), mo.md(why)], gap=0)})
