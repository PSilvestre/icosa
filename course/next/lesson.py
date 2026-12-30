"""Show code with its result, fold solutions and draw dependence arrows."""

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


def arrows(points, **relations):
    """Draw each named relation as arrows between the points of a one-space set.

    Stand-in for `points.plot(arrows={...})`, which the plan adds to Icosa.
    """
    names = {name for name, _ in points.points()}
    spots = [tuple(p) for _, p in points.points()]
    if len(names) != 1 or len(spots[0]) != 2:
        raise ValueError("arrows needs the points of one two-dimensional space")
    colours = ("#2b7bba", "#c2571a", "#6b8e23")
    if len(relations) > len(colours):
        raise ValueError(f"arrows draws at most {len(colours)} relations")
    step, left, below = 56, 36, 34
    (i0, j0), (i1, j1) = (tuple(f(axis) for axis in zip(*spots)) for f in (min, max))
    width = max((i1 - i0) * step + 2 * left, 110 * len(relations) + 20)
    height = (j1 - j0) * step + below + 56

    def at(i, j):
        return left + (i - i0) * step, height - below - (j - j0) * step

    [name] = names

    def text(p):
        return f"{name}[{p[0]},{p[1]}]"

    marks = []
    for n, (label, relation) in enumerate(relations.items()):
        colour = colours[n]
        for (_, a), (_, b) in relation.restrict(points, points).pairs():
            (x, y), (u, v) = at(*a), at(*b)
            dx, dy = u - x, v - y
            length = (dx * dx + dy * dy) ** 0.5
            if not length:
                raise ValueError(f"{label} relates the point {a} to itself")
            bend = 0.16 * (max(abs(b[0] - a[0]), abs(b[1] - a[1])) - 1)
            cx, cy = (x + u) / 2 - bend * dy, (y + v) / 2 + bend * dx
            tx, ty = u - cx, v - cy
            reach = (tx * tx + ty * ty) ** 0.5
            tx, ty = tx / reach, ty / reach
            ex, ey = u - 6 * tx, v - 6 * ty
            bx, by = ex - 8 * tx, ey - 8 * ty
            marks.append(
                f'<title>{text(a)} → {text(b)}</title><path d="M{x} {y}Q{cx:.1f} {cy:.1f} {bx:.1f} {by:.1f}" fill="none" '
                f'stroke="{colour}" stroke-width="1.6"/><path fill="{colour}" d="M{ex:.1f} '
                f"{ey:.1f}L{bx - 4 * ty:.1f} {by + 4 * tx:.1f}L{bx + 4 * ty:.1f} "
                f'{by - 4 * tx:.1f}z"/>'
            )
        marks.append(
            f'<path d="M{14 + 110 * n} 14h18" stroke="{colour}" stroke-width="3"/>'
            f'<text x="{38 + 110 * n}" y="18" text-anchor="start">{label}</text>'
        )
    marks += [
        f'<circle aria-label="{text(p)}" cx="{at(*p)[0]}" cy="{at(*p)[1]}" r="4.5"/>'
        for p in spots
    ]
    marks += [
        f'<text x="{at(i, 0)[0]}" y="{height - 10}">{i}</text>'
        for i in range(i0, i1 + 1)
    ]
    marks += [
        f'<text x="12" y="{at(0, j)[1] + 4}">{j}</text>' for j in range(j0, j1 + 1)
    ]
    marks.append(f'<text x="{at(i1, 0)[0] + 22}" y="{height - 10}">i</text>')
    marks.append(f'<text x="12" y="{at(0, j1)[1] - 16}">j</text>')
    caption = " and ".join(relations) + " between iterations"
    return mo.Html(
        f'<svg role="img" aria-label="{caption}" width="{width}" height="{height}" '
        f'viewBox="0 0 {width} {height}" fill="currentColor" text-anchor="middle" '
        f'font-family="system-ui, sans-serif" font-size="13">{"".join(marks)}</svg>'
    )
