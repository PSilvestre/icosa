"""Paired views of accesses, traversals, tile boundaries and parallel steps."""

from collections import Counter

import figures as f


def _requests(shift, reads, valid):
    def x(i):
        return 83 + i * 30

    slots = set(reads.values())
    outside = slots - valid
    marks = f.text(8, 16, "Visit i", "bold", "start")
    marks += f.rect(
        x(min(valid)) - 15, 105, 30 * len(valid), 35, "#e7f2eb", "#12333a", 1.8
    )
    failures = []
    for i, j in sorted(reads.items()):
        marks += f.dot(x(i), 33, 12, "#e5e9e9") + f.text(x(i), 38, i)
        marks += f.arrow(x(i), 48, x(j), 101, j not in valid)
        if j not in valid:
            failures.append(f"A[{i}] → X[{f.minus(j)}]")
    for j in range(-2, 8):
        bad = j in outside
        marks += f.text(x(j), 128, f.minus(j), "warning" if bad else "")
        if bad:
            marks += f.text(x(j), 110, "×", "warning")
        elif j in slots:
            marks += f.dot(x(j), 111, 3.2)
    marks += f.text(158, 161, f"Allocated X[{min(valid)}] … X[{max(valid)}]", "bold")
    label = "Shift d = " + (f"+{shift}" if shift > 0 else f.minus(shift))
    return f.panel(
        label,
        f.svg(320, 173, f"Requested addresses for shift {shift}", marks),
        "× Outside · " + " and ".join(failures)
        if failures
        else "All six requests fit.",
    )


def bounds(shift, requests, allocated):
    """Keep the allocation fixed while comparing two shifts."""
    valid = {j for _, [j] in allocated.points()}
    keep = [i for i, j in requests[shift].items() if j in valid]
    guard = "No guard is needed."
    skipped = len(requests[shift]) - len(keep)
    if skipped:
        end = "first" if min(keep) > 0 else "last"
        count = "visit" if skipped == 1 else f"{skipped} visits"
        guard = f"Guard the {end} {count}."
    return f.study(
        "Which reads leave the array?",
        f.pair(*(_requests(d, reads, valid) for d, reads in requests.items())),
        "The box encloses the array. Solid arrows end at valid addresses. "
        "Dashed arrows with × end outside it. Each visit A[i] requests X[i + d].",
        f"For d = {f.minus(shift)}, keep visits {min(keep)} through {max(keep)}. {guard}",
    )


def stamp(values, highlight):
    """Box one coordinate of a timestamp."""
    digits = [
        f'<b class="decide">{f.minus(v)}</b>' if k == highlight else f.minus(v)
        for k, v in enumerate(values)
    ]
    return '<span class="stamp">[' + ", ".join(digits) + "]</span>"


def _ranks(name, times, edges):
    rank = {p: k for k, p in enumerate(sorted(times, key=times.get))}
    p = rank[0, 1]
    c = rank[1, 0]
    marks = f.text(8, 16, "i ↓", "bold", "start") + f.text(278, 18, "j →", "bold")
    for k in range(3):
        marks += f.text(57 + k * 80, 16, k) + f.text(12, 48 + k * 65, k)
    for (i, j), visit in rank.items():
        x = 57 + 80 * j
        y = 43 + 65 * i
        label = "P " if visit == p else "C " if visit == c else ""
        color = "#ffe8df" if p > c else "#d4ede3"
        marks += f.rect(
            x - 23,
            y - 17,
            46,
            34,
            color if label else "#eff3f0",
            "#122f34" if label else "none",
            1.6,
        )
        marks += f.text(x, y + 5, label + str(visit), "bold" if label else "")
    for source, target in edges:
        i, j = source
        u, v = target
        marks += f.arrow(
            34 + 80 * j,
            62 + 65 * i,
            80 + 80 * v,
            24 + 65 * u,
            rank[source] > rank[target],
        )
    verdict = "× Reader runs too early." if p > c else "Producer runs first."
    return f.panel(
        name,
        f.svg(300, 196, name + " visit ranks", marks),
        f"P at visit {p} → C at visit {c}. {verdict}",
    )


def orders(selected, names, formulas, times, edges):
    """Compare visit ranks and the first coordinate that decides each order."""
    links = [(tuple(p), tuple(q)) for (_, p), (_, q) in edges.pairs()]
    other = 2 if selected == 3 else 3
    grids = f.pair(*(_ranks(names[k], times[k], links) for k in (selected, other)))
    rows = ""
    for name, formula, clock in zip(names, formulas, times, strict=True):
        p = clock[0, 1]
        c = clock[1, 0]
        index = 1 if p[0] == c[0] else 0
        position = "2nd" if index else "1st"
        verdict = "P first" if p < c else "C first ×"
        rule = f.minus(formula.replace(",", ", "))
        rows += f.row(
            f.th(f"{name}<br><code>[{rule}]</code>")
            + f.td(stamp(p, index))
            + f.td(stamp(c, index))
            + f.td(f"{position}<br>{verdict}", "done" if p < c else "bad")
        )
    compare = f.table(
        "First unequal coordinate",
        ["Order", "P time", "C time", "Decision"],
        rows,
        "order",
    )
    explanation = (
        "The first coordinate puts P before C.",
        "Reversing columns still keeps the earlier row first.",
        "C reads before P writes. Swapping the loops breaks this dependency.",
        "Both start with i+j = 1. The second coordinate i puts the writer first.",
    )[selected]
    return f.study(
        "Does the producer still run first?",
        grids + '<p class="small cent">P = producer [0,1] · C = consumer [1,0]. '
        "Numbers give visit ranks, starting at 0. Dashed arrows violate the required order.</p>"
        + compare,
        "Compare coordinates from left to right. The boxes mark the first difference. "
        "The smaller number runs first.",
        f"{names[selected]} · {explanation}",
        problem=times[selected][0, 1] > times[selected][1, 0],
    )


def _tile_columns(title, tiles, paths, summary):
    def x(j):
        return 56 + 68 * j

    owner = {tuple(p): col for (_, p), (_, [_, col]) in tiles.pairs()}
    labels = {p: name for name, p, _ in paths}
    marks = f.text(14, 17, "i ↓", "bold") + f.text(297, 18, "j →", "bold")
    for j in range(4):
        marks += f.text(x(j), 17, j)
    for i in range(2):
        y = 48 + 76 * i
        marks += f.text(14, y + 5, i)
        for j in range(4):
            tile = owner[i, j]
            color = ("#f0f3f1", "#c4e6dc", "#f9e3ae")[tile]
            label = labels.get((i, j), "")
            marks += f.rect(x(j) - 29, y - 16, 58, 32, color, "#718783")
            marks += f.text(x(j), y + 5, f"{label} T{tile}".strip(), "bold")
    rows = ""
    for name, source, target in paths:
        a = owner[source]
        b = owner[target]
        marks += f.arrow(x(source[1]), 66, x(target[1]), 106, a > b)
        route = "Inside" if a == b else "Forward" if a < b else "Back"
        rows += f.row(
            f.th(name) + f.td(f"T{a} → T{b}") + f.td(route, "bad" if a > b else "done")
        )
    diagram = f.svg(310, 152, title + " tile columns in the first two rows", marks)
    if rows:
        return f.panel(title, diagram + f.table("Tile edges", None, rows))
    return f.panel(title, diagram, summary)


def tiles(b, square, skewed, diagonals):
    """Track the two stencil edges across the first square tile boundary."""
    paths = []
    if b < 4:
        paths = [("A ↘", (0, b - 1), (1, b)), ("B ↙", (0, b), (1, b - 1))]
        edges = {(tuple(p), tuple(q)) for (_, p), (_, q) in diagonals.pairs()}
        assert all((p, q) in edges for _, p, q in paths)
    grids = f.pair(
        _tile_columns(
            "Square · j // b", square, paths, "The whole 4 × 4 grid fits inside T0."
        ),
        _tile_columns(
            "Skewed · (i + j) // b",
            skewed,
            paths,
            "Every edge moves forward or stays inside a tile.",
        ),
    )
    if paths:
        route = " &nbsp; · &nbsp; ".join(
            f"{name} [0,{p[1]}] → [1,{q[1]}]" for name, p, q in paths
        )
        answer = (
            f"At b = {b}, the square tiles depend on each other. "
            "Skew puts both ends of B in T1, removing the backward edge."
        )
    else:
        route = "No internal square boundary at b = 4."
        answer = "A single square tile has no other tile to wait for."
    return f.study(
        "When do tiles wait for each other?",
        '<p class="small">First two rows of a 4 × 4 grid. Both rows have tile row 0. '
        "T marks the tile column. A dashed arrow goes back to a smaller tile column.</p>"
        + grids
        + f'<p class="intro cent">{route}</p>',
        "A diagonal step adds 0 or 2 to i + j. Once skewed, neither tile coordinate "
        "can decrease. The symbol // means floor division.",
        answer,
    )


def waves(n, arrivals, left):
    """Drive the ready set and activity bars from the same start times."""
    widths = Counter(arrivals.values())
    counts = [widths[t] for t in range(len(widths))]
    if left:
        rule = "Wait for the cells above and to the left, when present."
        timing = "A cell starts at i + j. Equal sums put a diagonal of cells in the same step."
        peak = f"The widest diagonal needs {max(counts)} workers."
    else:
        rule = "Wait for the cell directly above, if present."
        timing = "Only the row index i matters. Every cell in a row starts together."
        peak = f"All {counts[0]} top-row cells start at step 0."
    answer = (
        f"{len(arrivals)} updates take {len(counts)} ticks with enough workers. {peak}"
    )
    symbols = {"done": "✓", "now": "▶", "idle": "·"}
    key = f.key(("✓ Done", "done"), ("▶ Active", "now"), ("· Waiting", "idle"))
    frames = []
    for step, count in enumerate(counts):
        rows = ""
        for i in range(n):
            cells = f.th(i)
            for j in range(n):
                time = arrivals[i, j]
                state = f.state(time, step)
                cells += f.td(f"{symbols[state]} {time}", state)
            rows += f.row(cells)
        grid = f.table("Step at which each cell starts", ["i ↓", *range(n)], rows)
        panels = f.pair(
            f.panel("Start step · column j across", grid, rule),
            f.panel("Cells active at each step", f.bars(counts, step)),
        )
        work = "1 cell runs" if count == 1 else f"{count} cells run"
        caption = f"Step {step} · <b>{work}.</b> {timing}"
        frames.append((panels + key, caption, answer))
    return f.study("Which cells can run together?", "", frames=frames, step=n - 1)
