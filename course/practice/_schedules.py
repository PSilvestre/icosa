"""Worked examples for schedules."""

from itertools import product

from ._layout import (
    branch,
    col,
    gap,
    grid,
    hi,
    horizontal,
    join,
    legend,
    note,
    ok,
    pair,
    sel,
    sequence,
    study,
    tab,
    variants,
    warn,
    xy,
)


def rankview(index, marker):
    label, clock = clocks[index]
    pts = list(product(range(3), repeat=2))
    ts = sorted(set(map(clock, pts)))
    rank = {p: ts.index(clock(p)) for p in pts}
    edges = [((i, j), (i + 1, j - 1)) for i in range(2) for j in [1, 2]]
    p, q = edges[0]
    delta = tuple(b - a for a, b in zip(clock(p), clock(q)))
    first = next((x for x in delta if x), 0)
    state = "tie" if first == 0 else ("forward" if first > 0 else "backward")
    color = {"tie": "#693d05", "forward": "#006151", "backward": "#962c12"}[state]
    dash = {"tie": "2 4", "forward": "none", "backward": "6 3"}[state]

    def loc(p):
        return 64 + 98 * p[1], 43 + 82 * p[0]

    bits = [
        f'<svg viewBox="0 0 310 238" role="img" aria-label="Visit ranks on the original grid. All four edges are {state}."><defs><marker id="edge-{marker}" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="5" markerHeight="5" orient="auto-start-reverse"><path d="M0 0L10 5L0 10Z" fill="{color}"/></marker></defs>'
    ]
    bits.append('<text x="5" y="16">i ↓</text><text x="284" y="16">j →</text>')
    for i in range(3):
        bits.append(
            f'<text x="8" y="{48 + i * 82}">{i}</text><text x="{60 + 98 * i}" y="16">{i}</text>'
        )
    for pt in pts:
        x, y = loc(pt)
        name = "P " if pt == p else "C " if pt == q else ""
        bits.append(
            f'<rect x="{x - 26}" y="{y - 16}" width="52" height="32" fill="#edf3f0" stroke="{color if name else "none"}" stroke-width="2" rx="4"/><text x="{x}" y="{y + 5}" text-anchor="middle">{name}{rank[pt]}</text>'
        )
    for src, dst in edges:
        x, y = loc(src)
        bits.append(
            f'<path d="M{x - 22},{y + 18}l-53,45" stroke="{color}" stroke-width="2.6" stroke-dasharray="{dash}" marker-end="url(#edge-{marker})"/>'
        )
    bits.append("</svg>")
    k = next((k for k, d in enumerate(delta) if d), None)
    marked = (
        "["
        + ",".join(
            f'<b class="decide">{d}</b>' if j == k else str(d)
            for j, d in enumerate(delta)
        )
        + "]"
    )
    return col(
        '<span class="clockname">'
        + [
            "Legal skew · reference",
            "Swap axes",
            "Reverse j",
            "Skew without tie-breaker",
        ][index]
        + f"</span>Clock {label}",
        join(bits) + sequence("P time " + xy(*clock(p)), "C time " + xy(*clock(q))),
        f"Change {marked} · <b>4 {state if first else 'tied'} edges</b>",
    )


clocks = [
    ("[i+j, i]", lambda p: (sum(p), p[0])),
    ("[j, i]", lambda p: p[::-1]),
    ("[i, −j]", lambda p: (p[0], -p[1])),
    ("[i+j]", lambda p: (sum(p),)),
]


def cmpclocks(k):
    return pair(rankview(0, f"reference-{k}"), rankview(k, f"case-{k}"))


def branch_order(ordered):
    return col(
        "Sequence · finish left first" if ordered else "Set · either may start",
        branch(
            "Sequence" if ordered else "Unordered set",
            "D[0]<br>↓<br>R[0]",
            "D[1]<br>↓<br>R[1]",
            ordered,
        ),
        "<b>6 guaranteed pairs.</b> Before R[1] come D[0], R[0] and D[1]."
        if ordered
        else "<b>2 guaranteed pairs.</b> Before R[1] only D[1] is required. The branches may interleave.",
    )


def status(before):
    return col(
        "Initialize · S → A" if before else "Complete · A → S",
        tab(
            ["Tick", "Event", "Task A", "Cell T"],
            [
                ["Start", "·", "Waiting", "Unset"],
                [
                    0,
                    "S" if before else "A",
                    sel("Waiting" if before else "Done"),
                    hi("Set") if before else sel("Unset"),
                ],
                [1, "A" if before else "S", "Done", "Set" if before else hi("Set")],
            ],
            "store",
        ),
        "Does seeing T set prove that A has finished? At tick 0, A still has to run."
        if before
        else "The store cannot set T until A finishes.",
    )


def delays(b):
    def val(x, y):
        if y > x:
            return gap
        d = 6 + x + b * y
        v, c = warn("−" + str(-d)) if d < 0 else sel("0") if d == 0 else ok(str(d))
        if (x, y) in [(0, 0), (6, 0), (6, 6)]:
            c += " corner"
        return (v, c)

    vals = [6 + x + b * y for x in range(7) for y in range(x + 1)]
    weight = 2 + b
    calculation = f"At [6,6] with b = {b}, the weight is 2{b} = {weight}, giving {weight} × 6 = {weight * 6}.".replace(
        "-", "−"
    )
    return (
        f'<span hidden data-corner="{calculation}"></span>'
        + grid(range(6, -1, -1), range(7), lambda y, x: val(x, y), "y ↑<br>x →")
        + note(
            f"{sum(v < 0 for v in vals)} reversals · {vals.count(0)} "
            + ("tie" if vals.count(0) == 1 else "ties")
            + f" · {sum(v > 0 for v in vals)} later"
        )
    )


def tiles(skew):
    def tile(i, j):
        return (i // 2, ((i if skew else 0) + j) // 2)

    def code(t):
        return "T" + str(t[0]) + str(t[1])

    def text(x, y, s, color="#182f32"):
        return f'<text style="fill:{color};font-weight:600" x="{x}" y="{y}" text-anchor="middle">{s}</text>'

    info = "B stays within T01." if skew else "B goes back from T01 to T00."
    marks = [
        f'<svg viewBox="0 0 310 282" role="img" aria-label="Tile regions on a four by four grid. A goes from tile T00 to T01. {info}">',
        text(20, 19, "i ↓"),
        text(292, 19, "j →"),
    ]
    seen = set()
    for i in range(4):
        marks.extend([text(64 + i * 66, 19, i), text(15, 63 + i * 62, i)])
        for j in range(4):
            t = tile(i, j)
            x, y = 31 + j * 66, 28 + i * 62
            start = t not in seen
            fill = ("#dee6eb", "#f2eadc")[(sum(t)) % 2]
            marks.append(
                f'<rect x="{x}" y="{y}" width="66" height="62" fill="{fill}" stroke="#fff" stroke-width="1.5"/>'
            )
            if start:
                marks.append(text(x + 21, y + 18, code(t)))
            seen.add(t)
    for i in range(4):
        for j in range(4):
            t = tile(i, j)
            x, y = 31 + j * 66, 28 + i * 62
            for line in ([f"M{x} {y}h66"] if i == 0 or tile(i - 1, j) != t else []) + (
                [f"M{x} {y}v62"] if j == 0 or tile(i, j - 1) != t else []
            ):
                marks.append(f'<path d="{line}" stroke="#344f50" stroke-width="2.4"/>')
    marks.append(
        '<path d="M31 276h264V28" fill="none" stroke="#344f50" stroke-width="2.4"/>'
    )
    for letter, x, y, dx, dy, color, dash in [
        ("A", 130, 66, 66, 62, "#006151", "none"),
        (
            "B",
            196,
            66,
            -66,
            62,
            "#344f50" if skew else "#9c3118",
            "2 4" if skew else "6 3",
        ),
    ]:
        key = "arr" + letter + str(int(skew))
        path = f"M{x + dx * 0.16} {y + dy * 0.16}l{dx * 0.83} {dy * 0.83}"
        marks.append(
            f'<defs><marker id="{key}" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="4" markerHeight="4" orient="auto"><path d="M0 0L10 5L0 10Z" fill="{color}"/></marker></defs>'
        )
        marks.append(
            f'<circle cx="{x}" cy="{y}" r="12" fill="{color}"/>'
            + text(x, y + 5, letter, "white")
        )
        marks.append(
            f'<path d="{path}" stroke="white" stroke-width="6"/><path d="{path}" stroke="{color}" stroke-width="3" stroke-dasharray="{dash}" marker-end="url(#{key})"/>'
        )
    return col(
        "Skew · use i+j for columns" if skew else "Square · use j for columns",
        join(marks)
        + "</svg>"
        + tab(
            ["Step", "From", "To", "Change"],
            [
                ["A ↘", "T00", "T01", ok("Forward")],
                [
                    "B ↙",
                    "T01",
                    "T01" if skew else "T00",
                    sel("Same tile") if skew else warn("Back"),
                ],
            ],
        ),
        "B stays inside T01. Only A crosses a tile boundary here."
        if skew
        else "A sends us from T00 to T01. B requires the reverse. Neither tile can finish first.",
    )


def lifetime(title, events):
    live = 0
    counts = []
    for e in events:
        live += 1 if e[0] == "D" else -1
        counts.append(live)
    peak = max(counts)
    return col(
        f"{title} · {peak * 128} MiB",
        horizontal(
            range(8),
            [("Event", events), ("Live", [hi(x) if x == peak else x for x in counts])],
            "Step",
        ),
        f"Dark cells mark the peak · {peak} × 128 MiB",
    )


def wave(both):
    return col(
        "Above and left · i + j" if both else "Above only · i",
        grid(
            range(4),
            range(4),
            lambda i, j: hi(3) if (i + j if both else i) == 3 else i + j if both else i,
            "i ↓<br>j →",
        ),
        "Cells per tick · " + ("1, 2, 3, 4, 3, 2, 1" if both else "4, 4, 4, 4"),
    )


def blocked_time(pixel, merged):
    i, j = pixel
    time = [i, j // 2, j]
    bands = [time] if merged else [time[:1], time[1:]]
    return [[v // 2 for v in band] + band for band in bands]


def blocks(merged):
    def clock(pixel):
        return [v for band in blocked_time(pixel, merged) for v in band]

    order = sorted(product(range(3), range(4)), key=clock)
    first = (0, 2)
    second = (1, 0)
    highlight = {first: sel, second: hi}
    deciding = next(
        k for k, (a, b) in enumerate(zip(clock(first), clock(second))) if a != b
    )

    def visit(pixel):
        rank = order.index(pixel)
        return highlight[pixel](rank) if pixel in highlight else rank

    def trace(pixel):
        bands = blocked_time(pixel, merged)
        if pixel in highlight:
            offset = deciding
            for band in bands:
                if offset < len(band):
                    band[offset] = f"<strong>{band[offset]}</strong>"
                    break
                offset -= len(band)
        return " ".join(xy(*band) for band in bands)

    grid_rows = [[i, i // 2, *(visit((i, j)) for j in range(4))] for i in range(3)]
    times = [[style(xy(*pixel)), trace(pixel)] for pixel, style in highlight.items()]
    times.append(["[2,0]", trace((2, 0))])
    return col(
        "One band · [i, tile, j]" if merged else "Two bands · [i] [tile, j]",
        tab(["Row i", "Row block", "j = 0", "1", "2", "3"], grid_rows, "ranks")
        + tab(["Pixel", "Time after blocking"], times, "times-blocked"),
        "Rows 0 and 1 share row block 0. The tile blocks also match, so the column block puts [1,0] first."
        if merged
        else "The row number breaks the tie. Row 0 finishes before row 1 starts, so [0,2] comes first.",
    )


def example_schedules():
    return study(
        "When does a clock violate an edge?",
        "Every arrow below requires a strictly later time. Only A2 moves. Compare the difference across each edge with zero.",
        sequence("A0", "A1", sel("A2"), "A3")
        + tab(
            ["A2 time", "A0 → A1", "A1 → A2", "A2 → A3", "Verdict"],
            [
                [4, 2, 2, 2, ok("Valid")],
                [2, 2, warn("0"), 4, warn("Tie")],
                [7, 2, 5, warn("−1"), warn("Back")],
            ],
        )
        + note(
            "A0 runs at 0, A1 at 2 and A3 at 6. Each cell is the target time minus the source time."
        ),
        "A zero difference needs another coordinate to break the tie. A negative difference in the first time coordinate has already reversed the edge.",
        "Move A3 to time 5. Which integer times now work for A2?",
        ("2 through 5", "3, 4 and 5", "3 and 4"),
        "3 and 4",
        "A2 must follow A1 at time 2 and precede A3 at time 5. Both endpoints would be ties.",
    )


def example_transform():
    return study(
        "Does the writer still come first?",
        "Each arrow goes one row down and one column left. The writer must come first. P writes at [0,1] and C reads at [1,0]. The numbers are visit ranks, starting at zero. Equal times share a rank.",
        variants(
            ("Swap axes", cmpclocks(1)),
            ("Reverse j", cmpclocks(2)),
            ("Drop the tie-breaker", cmpclocks(3)),
        )
        + legend(
            ("Forward", "edge forward"),
            ("Backward", "edge back"),
            ("Tied", "edge tied"),
        ),
        "Subtract P time from C time. The box marks the first nonzero change. It must be positive, as in the original [i,j] clock with change [1,−1]. All zeros mean a tie.",
        "If the clock is [i+j, j], what happens to the four edges?",
        ("All tied", "All backward", "All forward"),
        "All backward",
        "Each step adds 1 to i and subtracts 1 from j. The change [0,−1] puts the reader first.",
        invite="Before switching, predict the direction of the time change.",
    )


def example_tiles():
    return study(
        "Can we finish one tile at a time?",
        "Each pixel precedes its lower neighbours one column left and right when present. Follow A from pixel [0,1] and B from [0,2]. Heavy borders separate tiles. Divide each coordinate by 2 and round down for the tile ID. T01 is tile row 0, column 1.",
        pair(tiles(False), tiles(True)),
        "After skewing, each step adds 1 to i and either 0 or 2 to i+j. Neither tile coordinate can decrease. Once a path leaves a tile it cannot return.",
        "After skewing, which tile change does the step from pixel [1,1] to [2,0] make?",
        ("T00 → T10", "T01 → T01", "T01 → T11"),
        "T01 → T11",
        "After skewing, the sum stays 2, keeping tile column 1. The row tile changes from 0 to 1.",
        trace="Pixel [1,1] → [2,0]   ·   Skewed tiles T01 → T11",
        reasons={"T00 → T10": "T00 → T10 uses the square tiles."},
    )


def example_fusion():
    return study(
        "What makes the peak four times larger?",
        "Each decode D allocates 128 MiB. Resize R releases its photo after use. D0 and R0 work on photo 0. Each number in the Live row counts live photos just after that event.",
        lifetime("All decodes first", ["D0", "D1", "D2", "D3", "R0", "R1", "R2", "R3"])
        + lifetime(
            "One photo at a time", ["D0", "R0", "D1", "R1", "D2", "R2", "D3", "R3"]
        ),
        "Each photo still decodes before its resize. Moving R0 earlier frees its buffer before the next decode.",
        "If R0 also needs D1, which of the two orders shown is legal?",
        ("Only all decodes first", "Both orders", "Only one photo at a time"),
        "Only all decodes first",
        "In the paired order R0 runs at step 1 before D1 at step 2. The first order finishes both decodes before R0.",
    )


def example_trees():
    return study(
        "Same timestamps, different promises",
        "D decodes a photo. R resizes it. Each vertical arrow orders two actions on one photo. The root tells you whether the branches are ordered.",
        pair(branch_order(False), branch_order(True))
        + tab(
            ["Action", "D[0]", "R[0]", "D[1]", "R[1]"],
            [["Time", "[0,0,0]", "[0,0,1]", "[1,1,0]", "[1,1,1]"]],
            "times",
        )
        + note(
            "Both trees use [branch, photo, action]. Action 0 decodes and 1 resizes. Sequencing adds D[0] → D[1], D[0] → R[1], R[0] → D[1] and R[0] → R[1]."
        ),
        "A timestamp can describe one permitted execution. Only the branch rule tells you which cross-branch pairs are guaranteed.",
        "Which trees allow the execution D[1], D[0], R[1], R[0]?",
        ("Only the set", "Both trees", "Neither tree"),
        "Only the set",
        "Each decode precedes its resize. The sequence also requires R[0] before D[1], which this trace violates.",
    )


def example_farkas():
    return study(
        "When is the last tie gone?",
        "The write runs at 0. Read [x,y] runs at N + a·x + b·y in the first time coordinate. The difference is its delay. On 0 ≤ y ≤ x ≤ N, a minimum occurs at a corner. Set a = 1 and N = 6.",
        variants(*[(f"b = {b}", delays(b)) for b in [-3, -2, -1]])
        + legend(
            ("Negative · early", "warn"),
            ("0 · tied", "sel"),
            ("Positive · later", "ok"),
            ("Outside", "gap"),
        )
        + col(
            "Check the three corner weights",
            '<div class="formula">N + a·x + b·y = <b>1</b>·(N−x) + <b>(1+a)</b>·(x−y) + <b>(1+a+b)</b>·y</div>',
            "N−x, x−y and y are nonnegative and sum to N. At each corner one is N and the others vanish.",
        )
        + tab(
            ["Corner ◩", "Term", "Weight", "b = −3", "b = −2", "b = −1"],
            [
                ["[0,0]", "N−x", "1", 6, 6, 6],
                ["[6,0]", "x−y", "1+a = 2", 12, 12, 12],
                ["[6,6]", "y", "1+a+b = 2+b", warn("−6"), sel("0"), ok("6")],
            ],
        )
        + note(
            'The marked corners each have one surviving term. <span id="corner-work">At [6,6] with b = −3, the weight is 2−3 = −1, giving −1 × 6 = −6.</span> The weights work for any N. The smallest corner delay is the minimum over the triangle.'
        ),
        "A negative delay reverses the order. Zero needs a later time coordinate to break the tie. A strictly positive minimum puts every read after the write.",
        "Keep N = 6 but set a = 2. What is the smallest integer b with no ties or reversals?",
        ("−1", "−3", "−2"),
        "−2",
        "The weights become 1, 3 and 3+b. They must all be positive. At −3 the last corner ties. At −2 its delay is 6.",
        invite="Before changing b, predict the smallest corner delay.",
    )


def example_waves():
    return study(
        "Who can work at tick three?",
        "Each cell takes one tick. It waits for the specified neighbours that exist. Cell numbers give the earliest start with unlimited workers. Tick 3 is highlighted.",
        pair(wave(True), wave(False)),
        "Waiting for both neighbours spreads work across seven diagonal waves. Removing the left requirement lets each row start together. The same 16 cells take four ticks.",
        "On a 5 × 5 grid waiting for both above and left, how many ticks are needed?",
        ("Ten", "Nine", "Eight"),
        "Nine",
        "The last cell [4,4] starts at 8. Count all ticks from 0 through 8.",
    )


def example_rewrites():
    return study(
        "When can the children trade places?",
        "These two independent updates have no data dependence. Trace the same leaves through three trees. The numbers in brackets identify updates.",
        pair(
            col(
                "1 · Original order",
                branch("Sequence", "A[0]", "A[1]", True),
                "A[0] must precede A[1].",
            ),
            col(
                "2 · Remove the order",
                branch("Set · either first", "A[0]", "A[1]"),
                "No guaranteed pair.",
            ),
            col(
                "3 · Swap and order",
                branch("Sequence", "A[1]", "A[0]", True),
                "A[1] must now precede A[0].",
            ),
        ),
        "The root sets the rule. Swapping the displayed children of an unordered set alone cannot require a new order.",
        "If A[1] now needs the result of A[0], which trees guarantee the required order?",
        ("Only 1", "1 and 2", "Only 3"),
        "Only 1",
        "Tree 2 permits the reverse order. Tree 3 requires it. Only tree 1 forces A[0] first.",
    )


def example_bands():
    return study(
        "What changes if you merge before blocking?",
        "Visit each row from left to right. Pixel [i,j] starts at time [i, tile, j], where tile = floor(j / 2). A band groups consecutive coordinates. Merging bands leaves every time unchanged. Now block each band by 2.",
        col(
            "Follow pixel [0,2]",
            '<p>Divide each coordinate by 2 and round down. Put the block numbers before the original coordinates in each band.</p><dl class="steps"><div><dt>Start</dt><dd>[0,1,2]</dd></div><div><dt>Block numbers</dt><dd>[0,0,1]</dd></div><div><dt>One band after blocking</dt><dd>[0,0,1,0,1,2]</dd></div></dl>',
            "The grids show visit ranks from 0. Read times from the left. The underline marks the first difference between [0,2] and [1,0].",
        )
        + pair(blocks(False), blocks(True)),
        "The row block comes first in both orders. Row 2 belongs to block 1, so [2,0] stays at rank 8. Both orders are legal because ranks increase to the right in every row.",
        "Extend all three rows to columns 0 through 5. After merging and blocking, which pixel immediately follows [1,3]?",
        ("[1,4]", "[0,4]", "[2,0]"),
        "[0,4]",
        "Pixel [1,3] ends the block for columns 2 and 3 in rows 0 and 1. Visit [0,4] next. Row 2 waits until both rows finish.",
        reasons={
            "[1,4]": "[1,4] would follow in the separate-band order.",
            "[2,0]": "[2,0] belongs to row block 1.",
        },
    )


def example_expansion():
    return study(
        "How far does a required order spread?",
        "A must finish before B. Replace A with two copies X and B with three copies Y. Every copy inherits the original order.",
        sequence("A", "B")
        + tab(
            ["From", "X[0]", "X[1]", "Y[0]", "Y[1]", "Y[2]"],
            [[f"X[{i}]", "·", "·", hi("✓"), hi("✓"), hi("✓")] for i in range(2)]
            + [[f"Y[{i}]"] + ["·"] * 5 for i in range(3)],
        )
        + note(
            "✓ The row must precede the column. A dot means no required order. X[0] must precede Y[2]. Between X[0] and X[1] there is no required order."
        ),
        "The original edge expands to 2 × 3 = 6 required pairs. It imposes no order among copies on the same side.",
        "With three copies of A and four copies of B, how many required pairs are there?",
        ("12", "6", "7"),
        "12",
        "Each of the three copies of A must finish before all four copies of B. Multiply 3 by 4.",
    )


def example_extension():
    return study(
        "What makes S a completion marker?",
        "A runs a task. S sets the private cell T. Both schedules extend A with the same store. The mark “status” labels both groups without imposing order. Arrows show required order. Read the state after each event.",
        pair(status(True), status(False))
        + legend(("S sets T", "hi"), ("Other states at tick 0", "sel")),
        "The cell and group name stay fixed. Only the edge A → S guarantees that seeing T set means the work has finished.",
        "Remove the edge but keep the mark and store. Which strict orders can a new schedule choose?",
        ("Either order", "Only A then S", "Only S then A"),
        "Either order",
        "The mark names the group and the store writes T. Neither fact forces the order of the two operations.",
    )


def example_search():
    return study(
        "What proves trial 3 impossible?",
        "The chain requires U3 before U2, U2 before U1 and U1 before U0. The outlined trial closes the chain by adding U0 before U3. The cap limits solver work. Here Shared only tries clocks that increase with i. Pluto also tries clocks that decrease with i.",
        col(
            "Independent cycle check · trial 3 only",
            sequence("U3", "U2", "U1", "U0", warn("U3")),
            "Every arrow requires a strictly later time. Following the loop would put U3 after itself.",
        )
        + tab(
            ["Trial", "Rules", "Solver", "Cap", "Result"],
            [
                [1, "Chain", "Shared", "10,000", "Exhausted"],
                [2, "Chain", "Pluto", "10,000", "Checked"],
                [sel(3), "Closed", "Pluto", "10,000", "Stalled"],
                [4, "Chain", "Pluto", "0", "Limit"],
            ],
            "trials",
        )
        + tab(
            ["Result", "What it establishes"],
            [
                ["Exhausted", "No clock increasing with i works."],
                ["Checked", "Pluto found a valid clock, time −i."],
                ["Stalled", "Search stopped without a proof."],
                ["Limit", "Zero work allowed. No search."],
            ],
            "gloss",
        ),
        "The cycle proves impossibility. A stalled search alone says only that this search found no schedule.",
        "Remove U2 → U1 from trial 3. If search stalls again, which order satisfies the remaining edges?",
        ("No valid order", "U3, U2, U1, U0", "U1, U0, U3, U2"),
        "U1, U0, U3, U2",
        "Removing U2 → U1 breaks the cycle. U1 precedes U0, then U0 precedes U3 and U3 precedes U2. This order witnesses feasibility even if search stalls.",
    )
