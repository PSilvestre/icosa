"""Code display, exercise solutions and iteration-space arrows for the notebooks."""

import re

import marimo as mo
from marimo._runtime.context import get_context

_STEP, _MARGIN = 62, 40


def _cell(output, wrapper):
    """Return the code of the calling cell without the wrapper, then its output."""
    context = get_context()
    source = context.graph.cells[context.cell_id].code
    code = re.sub(rf"{wrapper}\((.*)\)\s*$", r"\1", source, flags=re.DOTALL).strip()
    parts = [mo.md(f"```python\n{code}\n```")]
    if isinstance(output, (bool, int, list, tuple)):
        parts.append(mo.md(f"```\n{output}\n```"))
    elif output is not None:
        parts.append(mo.as_html(output))
    return mo.vstack(parts)


def show(output=None):
    """Show the code of the calling cell above its output."""
    return _cell(output, "show")


def solution(output):
    """Fold the code and output of the calling cell under one heading."""
    return mo.accordion({"Solution": _cell(output, "solution")})


def arrows(*relations):
    """Draw pairs of two-dimensional points on one grid, one colour per relation."""
    colours = ("#0b6fa4", "#c2571a")
    groups = [[(a, b) for (_, a), (_, b) in r.pairs()] for r in relations]
    points = {tuple(p) for group in groups for pair in group for p in pair}
    columns, rows = max(i for i, _ in points), max(j for _, j in points)
    width, height = columns * _STEP + 2 * _MARGIN, rows * _STEP + 2 * _MARGIN

    def at(i, j):
        return _MARGIN + i * _STEP, height - _MARGIN - j * _STEP

    marks = []
    for n, colour in enumerate(colours):
        marks.append(
            f'<marker id="head{n}" viewBox="0 0 8 8" refX="13" refY="4" markerWidth="7" '
            f'markerHeight="7" orient="auto"><path d="M0 0L8 4L0 8z" fill="{colour}"/></marker>'
        )
    for n, (group, colour) in enumerate(zip(groups, colours)):
        for source, target in group:
            (x, y), (u, v) = at(*source), at(*target)
            reach = max(abs(target[0] - source[0]), abs(target[1] - source[1]))
            bend = 0.18 * (reach - 1)
            cx, cy = (x + u) / 2 + bend * (y - v), (y + v) / 2 + bend * (u - x)
            marks.append(
                f'<path d="M{x} {y}Q{cx} {cy} {u} {v}" fill="none" stroke="{colour}" '
                f'stroke-width="1.6" marker-end="url(#head{n})"/>'
            )
    for i, j in sorted(points):
        x, y = at(i, j)
        marks.append(f'<circle cx="{x}" cy="{y}" r="4.5" fill="#1f2933"/>')
    for i in range(columns + 1):
        marks.append(f'<text x="{at(i, 0)[0]}" y="{height - 12}">{i}</text>')
    for j in range(rows + 1):
        marks.append(f'<text x="14" y="{at(0, j)[1] + 4}">{j}</text>')
    marks.append(f'<text x="{width - 12}" y="{height - 12}">i</text>')
    marks.append('<text x="14" y="16">j</text>')
    return mo.Html(
        f'<svg role="img" aria-label="Arrows between iterations" width="{width}" '
        f'height="{height}" viewBox="0 0 {width} {height}" text-anchor="middle" '
        f'font-family="system-ui, sans-serif" font-size="13">{"".join(marks)}</svg>'
    )
