"""Small tables, lattice points and relation diagrams for executable chapters."""

from collections import Counter
from html import escape
from math import ceil

import figures as f


def trace(caption, columns, rows, *, focus=(), errors=(), ticks=None, step=None):
    """Align values by column. On small screens repeat the labels for wide traces."""
    columns = list(columns)
    rows = [(str(name), list(values)) for name, values in rows]
    for label, values in rows:
        if len(values) != len(columns):
            raise ValueError(f"{label} needs one value per column")
    size = len(columns)
    margin = max(len(label) for label, _ in rows) * 8 + 12
    widths = [
        max(2, len(str(label)), *(len(str(v[j])) for _, v in rows if v[j] is not None))
        for j, label in enumerate(columns)
    ]
    blocks = min(size, ceil(sum(9 * w + 6 for w in widths) / max(100, 278 - margin)))

    def cell(i, j, value, time):
        point = i, j
        if point in errors:
            cls = "bad"
        elif ticks and point in ticks:
            cls = f.state(ticks[point], time)
        elif point in focus:
            cls = "now"
        else:
            cls = "idle" if value is None else ""
        return f.td(escape(str(value)) if value is not None else "", cls)

    def grid(start, end, time):
        labels = ["", *(escape(str(x)) for x in columns[start:end])]
        body = "".join(
            f.row(
                f.th(escape(name))
                + "".join(cell(i, j, values[j], time) for j in range(start, end))
            )
            for i, (name, values) in enumerate(rows)
        )
        return f.table(caption, labels, body, "trace")

    def draw(time):
        full = grid(0, size, time)
        if blocks <= 1:
            return full
        narrow = "".join(
            grid(k * size // blocks, (k + 1) * size // blocks, time)
            for k in range(blocks)
        )
        return f'<div class="full">{full}</div><div class="compact">{narrow}</div>'

    title = escape(caption)
    if not ticks:
        return f.study(title, draw(None))
    active = Counter(ticks.values())
    counts = [active[i] for i in range(max(active) + 1)]
    frames = []
    for t, count in enumerate(counts):
        body = draw(t)
        if max(counts) > 1:
            body += f.panel("Active operations per step", f.bars(counts, t))
        labels = f.key(("Done", "done"), ("Active", "now"), ("Waiting", "idle"))
        frames.append((body + labels, f"Step {t} · {count} active", ""))
    return f.study(
        title, "", step=len(counts) // 2 if step is None else step, frames=frames
    )


def _picture(caption, width, height, marks):
    content = f.svg(width, height, caption, "".join(marks))
    return f.study(escape(caption), content)


def lattice(
    caption, xs, ys, points, *, axes=("i", "j"), removed=(), project=False, ringed=()
):
    """Mark included points, counterexamples and optional vertical projections."""
    xs, ys = list(xs), list(ys)
    points, removed = set(points), set(removed)
    step = min(44, 228 // max(1, len(xs) - 1), 300 // max(1, len(ys) - 1))
    top = 43
    floor = top + (len(ys) - 1) * step
    width = 89 + step * (len(xs) - 1)
    marks = [
        f.text(18, 18, axes[1] + " ↑", "bold"),
        f.text(width - 14, floor + 32, axes[0] + " →", "bold"),
    ]
    for j, y in enumerate(reversed(ys)):
        v = top + j * step
        marks.append(f'<text x="18" y="{v + 5}">{y}</text>')
        marks.append(
            f'<path d="M35 {v}H{width - 22}" stroke="currentColor" opacity=".16"/>'
        )
    for i, x in enumerate(xs):
        u = 47 + i * step
        marks.append(
            f'<path d="M{u} 30V{floor + 11}" stroke="currentColor" opacity=".16"/>'
        )
        if project and any(px == x for px, _ in points):
            marks.append(
                f'<rect x="{u - 10}" y="{floor + 15}" width="21" height="23" rx="4" fill="#08786a"/>'
            )
            ink = "white"
        else:
            ink = "currentColor"
        marks.append(f'<text x="{u}" y="{floor + 32}" fill="{ink}">{x}</text>')
        for j, y in enumerate(reversed(ys)):
            v = top + j * step
            if (x, y) in removed:
                marks.append(
                    f'<path d="M{u - 5} {v - 5}l10 10m-10 0l10 -10" stroke="#cf502e" stroke-width="3"/>'
                )
            elif (x, y) in points:
                if (x, y) in ringed:
                    marks.append(
                        f'<circle cx="{u}" cy="{v}" r="10" stroke="#122f34" fill="none" stroke-width="2"/>'
                    )
                marks.append(
                    f'<circle cx="{u}" cy="{v}" r="6" fill="#08786a"><title>({x}, {y})</title></circle>'
                )
            else:
                marks.append(f'<circle cx="{u}" cy="{v}" r="2" opacity=".36"/>')
    return _picture(caption, width, floor + 46, marks)


def arrows(caption, columns, links, *, start=None):
    """Draw consecutive relations, highlighting every path from one chosen input."""
    width = 308
    height = 52 + 39 * max(len(items) for _, items in columns)
    marks = []
    active = {start} if start is not None else set(columns[0][1])
    previous = {}
    for i, (title, items) in enumerate(columns):
        x = 34 + i * (width - 68) // (len(columns) - 1)
        marks.append(f'<text x="{x}" y="20" font-weight="600">{escape(title)}</text>')
        positions = {
            item: (x, 36 + (height - 36) * (2 * j + 1) // (2 * len(items)))
            for j, item in enumerate(items)
        }
        if i:
            reached = set()
            for a, b in sorted(links[i - 1]):
                u, v = previous[a]
                _, w = positions[b]
                color = "#08786a" if a in active else "currentColor"
                if a in active:
                    reached.add(b)
                opacity = 1 if a in active else 0.22
                marks.append(
                    f'<g opacity="{opacity}" stroke="{color}" stroke-width="{2.5 if a in active else 1}" fill="none">'
                    f'<path d="M{u + 29} {v}C{u + 60} {v} {x - 60} {w} {x - 32} {w}m-7 -4l7 4 -7 4"/></g>'
                )
            active = reached
        for item, (u, v) in positions.items():
            color = "#08786a" if item in active else "currentColor"
            marks.append(
                f'<rect x="{u - 29}" y="{v - 14}" width="58" height="28" rx="6" fill="{color}" fill-opacity=".09" stroke="{color}"/>'
            )
            marks.append(f'<text x="{u}" y="{v + 5}">{escape(str(item))}</text>')
        previous = positions
    return _picture(caption, width, height, marks)


def interval(caption, ticks, endpoint, points):
    """Compare the right endpoint of a segment with the lattice points on it."""
    left = 20
    spacing = 63
    origin = ticks[0]
    width = left * 2 + spacing * (ticks[-1] - origin)
    stop = left + spacing * float(endpoint - origin)
    marks = [
        f'<path d="M{left} 60H{width - left}" stroke="currentColor" opacity=".3"/>',
        f'<path d="M{left} 60H{stop}" stroke="#08786a" stroke-width="6"/>',
        f'<text x="{stop}" y="17">{endpoint}</text>',
        f'<path d="M{stop} 24v24m-5 -6l5 6 5 -6" fill="none" stroke="#cf502e" stroke-width="2"/>',
    ]
    for tick in ticks:
        x = left + spacing * (tick - origin)
        fill = "#08786a" if tick in points else "currentColor"
        radius = 8 if tick in points else 3
        marks.append(f'<circle cx="{x}" cy="60" r="{radius}" fill="{fill}"/>')
        marks.append(f'<text x="{x}" y="90">{tick}</text>')
    return _picture(caption, width, 102, marks)
