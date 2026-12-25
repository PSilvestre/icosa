"""Small diagrams for reading coordinates, relations and scans."""

import figures as f

_INK = "#122f34"
_GREEN = "#006552"


def _points(domain):
    return {tuple(p) for _, p in domain.points()}


def _photo(label, rows, columns, cell):
    body = "".join(f.row(f.th(i) + "".join(cell(i, j) for j in columns)) for i in rows)
    return f.table(label, ["i ↓", *columns], body, "photo")


def pixels(visits, added):
    """Follow an extra column from a photo to the coordinate plane."""
    points = _points(visits)
    new = _points(added)
    width = max(j for _, j in points) + 1
    rows = range(3)
    columns = range(width + 1)

    def cell(i, j):
        style = "idle new" if (i, j) in new else "now" if j == width - 1 else ""
        return f.td(f"{i},{j}", style)

    def x(i):
        return 69 + i * 75

    def y(j):
        return 44 + (width - j) * 35

    last = f"A[2,{width - 1}]"
    marks = [
        f.rect(x(0), y(width - 1), 150, 35 * (width - 1), "#f3f7f5", "#425e5e", 1.8),
        f.text(36, 16, "Column j ↑", "bold", "start"),
        f.text(144, y(0) + 51, "Row i →", "bold"),
        f.text(238, y(width - 1) + 5, last, "bold", "start"),
        f.text(245, y(width) + 5, f"+{len(new)} visits", "bold", "start"),
    ]
    for j in columns:
        dash = 'stroke-dasharray="3 4"' if j == width else ""
        marks.append(f.text(36, y(j) + 5, j))
        marks.append(f.line(x(0), y(j), x(2), y(j), "#95aca9", 1, dash))
    for i in rows:
        marks.append(f.text(x(i), y(0) + 26, i))
        marks.append(f.line(x(i), y(width), x(i), y(0)))
    for i, j in sorted(points):
        marks.append(f.dot(x(i), y(j), 5))
        if j == width - 1:
            marks.append(f.dot(x(i), y(j), 10, "none", _INK, 1.8))
    for i, j in sorted(new):
        marks.append(f.dot(x(i), y(j), 7, "white", _INK, 2))

    photo = f.panel(
        "Photo · column j across",
        _photo("Pixel coordinates", rows, columns, cell)
        + f.key((f"Last j = {width - 1}", "now"), ("New column", "idle new")),
        f"Each cell gives i,j. Row i increases downward. The last existing pixel is {last}.",
    )
    plot = f.panel(
        "Visits · column j upwards",
        f.svg(320, y(0) + 63, "Three new visits above the rectangle", "".join(marks)),
        f"Rings mark the last existing column. Open circles add j = {width}.",
    )
    return f.study(
        "Where does the new column go?",
        f.pair(photo, plot),
        f"The rectangle spans 0 ≤ i ≤ 2 and 0 ≤ j ≤ {width - 1}. "
        "All three open circles lie outside it.",
        f"Width {width} → {width + 1}. Each row gains one visit. "
        f"The count rises from <b>{len(points)} to {len(points) + len(new)}</b>.",
    )


def extrema(n, points, endings, final, by_column):
    """Keep the original pixel axes fixed even when the clock is transposed."""
    group = "column" if by_column else "row"
    inner = "i" if by_column else "j"
    last = f"P[{final[0]},{final[1]}]"
    marks = [
        f.text(42, 14, "Column j →", "bold", "start"),
        f.text(14, 32, "i ↓", "bold"),
    ]
    for i in range(7):
        y = 58 + i * 39
        marks.append(f.text(14, y + 5, i))
        marks.append(f.text(40 + i * 41, 32, i))
        for j in range(7):
            x = 40 + j * 41
            if (i, j) in points:
                marks.append(f.dot(x, y, 5.5))
                if (i, j) in endings.values():
                    marks.append(f.dot(x, y, 10, "none", _INK, 2))
                if (i, j) == final:
                    marks.append(f.dot(x, y, 15, "none", _INK, 2.2))
            elif i == j == n:
                marks.append(f.text(x, y + 5, "×", "warning"))
            else:
                marks.append(f.dot(x, y, 1.6, "#bbc9c6"))
    triangle = f.panel(
        f"N = {n} · i + j ≤ {n}",
        f.svg(314, 314, f"Visits in the triangle ending at {last}", "".join(marks)),
        f"Large dots are visits. A ring ends a {group}. The double ring marks {last}. "
        f"× marks the impossible pair [{n},{n}].",
    )
    rows = []
    for k, (i, j) in sorted(endings.items()):
        is_last = (i, j) == final
        label = f"[{i},{j}]" + (" · final" if is_last else "")
        rows.append(f.row(f.th(k) + f.td(label, "now" if is_last else "")))
    scan = f.panel(
        f"Scan one {group} at a time",
        f"<p>Within each {group}, {inner} increases.</p>"
        + f.table("Last visits", [group.title(), "Last [i,j]"], "".join(rows)),
    )
    return f.study(
        "Which pixel comes last?",
        f.pair(triangle, scan),
        f"The inner index {inner} returns to zero at the start of each new {group}. "
        f"The final visit is <b>{last}</b>.",
        f"The separate maxima give {n} + {n} = {2 * n}, outside the triangle. "
        f"By row the scan ends at [{n},0]. By column it ends at [0,{n}].",
    )


def stairs(s, q, inverse):
    """Align the discrete differences with the same pixels as the graph."""

    def x(i):
        return 45 + 32 * i

    def y(height):
        return 176 - 35 * height

    marks = [f.text(8, 16, f"Group q = floor(i / {s})", "bold", "start")]
    for j in range(5):
        marks.append(f.text(20, y(j) + 5, j))
        marks.append(f.line(x(0), y(j), x(8), y(j)))
    marks.append(
        f.line(x(0), y(0), x(8), y(8 / s), "#526c70", 1.5, 'stroke-dasharray="5 4"')
    )
    marks.extend([f.text(20, 199, "i", "bold"), f.text(15, 230, "Δ", "bold")])
    jumps = []
    for i in range(9):
        v = q[i]
        delta = v - q[i - 1] if i else None
        if i:
            marks.append(f.line(x(i - 1), y(q[i - 1]), x(i), y(q[i - 1]), _GREEN, 2))
        if delta:
            jumps.append(str(i))
            marks.append(f.line(x(i), y(q[i - 1]), x(i), y(v), _GREEN, 2))
            marks.append(
                f.line(
                    x(i), y(v) + 11, x(i), 181, "#12453e", 1.3, 'stroke-dasharray="2 3"'
                )
            )
            marks.append(f.dot(x(i), y(v), 10, "white", _INK, 2))
        marks.append(f.dot(x(i), y(v), 5))
        marks.append(f.text(x(i), 199, i))
        marks.append(f.rect(x(i) - 14, 211, 28, 28, _GREEN if delta else "#edf1ef"))
        label = f"+{delta}" if delta else "0" if i else "–"
        color = "white" if delta else _INK
        marks.append(
            f'<text x="{x(i)}" y="230" text-anchor="middle" fill="{color}">{label}</text>'
        )

    forward = f.panel(
        "Forward · pixel to group",
        f.svg(
            320,
            246,
            "Height changes for pixels 1 to 8 at " + ", ".join(jumps),
            "".join(marks),
        ),
        "Dashes trace i / s. Dots give the floor. Rings mark jumps. Δ compares "
        "adjacent pixels. The dash at 0 means the previous pixel is outside this plot.",
    )
    rows = "".join(
        f.row(
            f.th(f.minus(q[i])) + f.td(f.minus(i), "done focus" if i in inverse else "")
        )
        for i in range(-s - 1, 1)
    )
    backward = f.panel(
        "Inverse · which pixels are in group −1?",
        f.table("Negative group", ["Group q", "Pixel i"], rows),
        "Outlined cells give every pixel in group −1. Zero begins a different group.",
    )
    return f.study(
        "Where does the height change?",
        f.pair(forward, backward),
        f"Across all integers, the height jumps by 1 at every multiple of {s}. "
        f"That includes pixel 0, where it rises from group {f.minus(q[-1])} to group {q[0]}. "
        f"The next jump is at {s}. Height 2 begins at pixel {2 * s}.",
        f"The group number grows. The jump pattern repeats every {s} pixels. "
        "Floor rounds down, so pixel −1 belongs to group −1.",
    )


def gallery(domain, n):
    """Follow a row of comparison numbers through a change of axes."""
    numbers = {point: k for k, point in enumerate(sorted(_points(domain)), 1)}

    def cell(i, j):
        if (i, j) not in numbers:
            return f.td("", "flat")
        return f.td(numbers[i, j], "now" if i == n - 1 else "")

    ticks = range(n)
    table = _photo("Comparison number in row order", ticks, ticks, cell)
    step = min(45, 244 // (n - 1))
    top = 43
    floor = top + (n - 1) * step
    left = (320 - (n - 1) * step) // 2

    marks = [
        f.text(left - 24, 16, "Photo j ↑", "bold", "start"),
        f.text(160, floor + 48, "Photo i →", "bold"),
    ]
    for k in ticks:
        x = left + k * step
        y = floor - k * step
        marks.append(f.text(left - 24, y + 5, k))
        marks.append(f.text(x, floor + 24, k))
        marks.append(f.line(left, y, 320 - left, y))
        marks.append(f.line(x, top, x, floor))
    for (i, j), value in numbers.items():
        x = left + i * step
        y = floor - j * step
        active = i == n - 1
        marks.append(f.dot(x, y, 12, _GREEN if active else "#edf1ef"))
        color = "white" if active else _INK
        marks.append(
            f'<text x="{x}" y="{y + 5}" text-anchor="middle" '
            f'fill="{color}">{value}</text>'
        )
    return f.study(
        "Where are the newest photo’s comparisons?",
        f.pair(
            f.panel("Table · i down, j across", table),
            f.panel(
                "Plot · i across, j up",
                f.svg(
                    320,
                    floor + 60,
                    "New comparisons in the right column",
                    "".join(marks),
                ),
            ),
        ),
        f"Photo {n - 1} contributes the last row in the table and the rightmost "
        f"column in the plot. Both show comparisons {len(numbers) - n + 1} through {len(numbers)}.",
    )


def mapping(label, source, target, edges, *, selected=None):
    """Keep both spaces visible, including unreachable targets."""
    height = 42 * max(len(source[1]), len(target[1])) + 8

    def y(group, index):
        indices = group[1]
        return 4 + (height - 8) * (indices.index(index) + 0.5) / len(indices)

    marks = []
    for i, j in sorted(edges):
        marks.append(f.arrow(79, y(source, i), 200, y(target, j)))
    for group, x in [(source, 43), (target, 236)]:
        name, indices = group
        covered = {i if group == source else j for i, j in edges}
        for k in indices:
            v = y(group, k)
            point = f"{name}[{k}]"
            fill = "#d4ede3" if k in covered else "#edf1ef"
            stroke = _INK if point == selected else "#b0c5bf"
            if group == target and k not in covered:
                fill = "#ffe8df"
                stroke = "#a12c16"
                marks.append(f.text(273, v + 5, "empty", "warning", "start"))
            marks.append(
                f.rect(
                    x - 32, v - 14, 64, 28, fill, stroke, 3 if point == selected else 1
                )
            )
            marks.append(f.text(x, v + 5, point, "bold" if point == selected else ""))
    return f.svg(332, height, label, "".join(marks))
