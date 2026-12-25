"""Worked examples for systems."""

import math

from ._layout import (
    at,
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


def repeated_squares(width):
    occurrences = []
    for tile, start in enumerate(range(0, 8, width)):
        end = min(start + width, 8)
        row = ["·"] * 9
        for i in range(start, end + 1):
            shared = 0 < i < 8 and i % width == 0
            row[i] = hi("◆") if shared else ok("●")
        occurrences.append((f"Tile {tile}", row))
    extra = len(occurrences) - 1
    repeats = "1 repeat" if extra == 1 else f"{extra} repeats"
    label = f"w{width} · {width + 1} slots · {repeats}"
    return (
        '<div class="midstrip"><h3>'
        + label
        + "</h3>"
        + horizontal(range(9), occurrences, "Mid")
        + "</div>"
    )


def width_choice(cap, winners, cost, chart, records):
    label = "No width fits"
    reason = "Even one output needs two slots."
    if winners:
        repeats, slots, width = cost
        names = " and ".join(f"w{w}" for w in winners)
        label = f"Best · {names} · {repeats} repeat{'s' if repeats != 1 else ''} · {slots} slots"
        if len(winners) > 1:
            reason = "w8 and w9 tie. Both fit all eight outputs in one tile."
        else:
            shared = [f"Mid[{i}]" for i in range(width, 8, width)]
            reason = " and ".join(shared) + (
                " repeats." if repeats == 1 else " repeat."
            )
    status = "instant" if winners else "instant failed"
    outcome = f'<div class="{status}" role="status">{label}<span>{reason}</span></div>'
    figure = col(
        f"8 outputs · cap {cap}",
        chart,
        "● Frontier · ○ Dominated · × Over cap · Ring = best"
        if winners
        else "● Frontier · ○ Dominated · × Over cap",
    )
    table_id = f"costs-{cap}"
    table = tab(["Width", "Repeats", "Slots", "Cap"], records)
    values = (
        '<section class="widths"><h3>Compare widths</h3>'
        f'<button type="button" aria-expanded="false" aria-controls="{table_id}">Exact costs by width</button>'
        f'<div id="{table_id}">{table}</div></section>'
    )
    return outcome + pair(figure, values)


def width_costs(n, limit, reuse):
    for w in range(1, limit + 1):
        if reuse:
            yield w, (n - 1) // w, min(w, n) + 1
        else:
            yield w, 2 * math.ceil(n / w), 128 * w


def costs(n, cap, reuse=False, upto=None):
    rows = list(width_costs(n, upto or n, reuse))
    cand = [(x, y, w) for w, x, y in rows if y <= cap]
    best = min(cand)[2] if cand else None
    marks = []

    def text(x, y, label, anchor="middle"):
        return f'<text x="{x}" y="{y}" text-anchor="{anchor}">{label}</text>'

    maxy = 10 if reuse else 1280

    def Y(v):
        return 284 - 243 * v / maxy

    def X(v):
        return 55 + v * (29 if reuse else 10.5)

    ycap = Y(cap)
    yunit = "Peak slots" if reuse else "Peak MiB"
    xunit = "Repeated evaluations" if reuse else "Ticks"
    title = f"{yunit} ↑"
    marks.append(
        f'<svg viewBox="0 0 310 344" role="img" aria-label="Costs by width, listed in the adjacent table. The budget is {cap}."><rect fill="#ecf5f0" x="48" y="{ycap}" width="246" height="{284 - ycap}"/>'
    )
    marks.append(text(5, 17, title, "start") + text(303, 17, f"Cap {cap}", "end"))
    for y in [0, 2, 4, 6, 8, 10] if reuse else [0, 256, 512, 768, 1024, 1280]:
        if abs(Y(y) - ycap) < 17:
            continue
        marks.append(f'<path d="M47 {Y(y)}h247" stroke="#cdded9"/>')
        marks.append(text(42, Y(y) + 5, y, "end"))
    marks.append(
        f'<path d="M47 {ycap}h247" stroke="#132e32" stroke-width="2" stroke-dasharray="5 3"/>'
    )
    marks.append(text(42, ycap + 5, cap, "end"))
    for x in (
        range(8)
        if reuse
        else ([0, 2, 4, 6, 8, 12, 16] if n == 8 else [0, 2, 4, 6, 8, 10, 14, 18])
    ):
        marks.append(text(X(x), 305, x))
    marks.append(text(163, 332, xunit + " →"))
    records = []
    for x, y in sorted({(x, y) for _, x, y in rows}, key=lambda p: p[1]):
        group = [w for w, a, b in rows if (x, y) == (a, b)]
        front = not any(a <= x and b <= y and (x, y) != (a, b) for _, a, b in rows)
        label = ", ".join(f"w{w}" for w in group)
        hit = best in group
        if hit:
            marks.append(
                f'<circle cx="{X(x)}" cy="{Y(y)}" r="10" stroke="#132e32" stroke-width="2" fill="white"/>'
            )
        marks.append(
            f'<circle cx="{X(x)}" cy="{Y(y)}" r="5.6" stroke="#123b36" stroke-width="1.8" fill="{"#006151" if front else "white"}"/>'
        )
        marks.append(
            text(
                X(x) + 12,
                Y(y) - 6,
                label
                + (" · 512" if cap == 500 and y == 512 else "")
                + (" ×" if y > cap else ""),
                "start",
            )
        )
        records.append(
            [
                label,
                x,
                y,
                hi("Best") if hit else (ok("Fits") if y <= cap else warn("Over")),
            ]
        )
    marks.append("</svg>")
    winners = [w for w, x, y in rows if best and (x, y) == min(cand)[:2]]
    if reuse:
        return width_choice(cap, winners, min(cand, default=None), join(marks), records)
    verdict = (
        "No width fits"
        if not winners
        else "Best · "
        + " and ".join("w" + str(w) for w in winners)
        + (" tie" if len(winners) > 1 else "")
    )
    if not best:
        msg = f"The smallest width needs {rows[0][2]} MiB."
    else:
        msg = (
            f"At w{best}, "
            + " + ".join(str(min(best, n - i)) for i in range(0, n, best))
            + f" photos take {math.ceil(n / best)} × 2 = {min(cand)[0]} ticks. "
        )
        if best < n and rows[best][1] == min(cand)[0]:
            msg += f"w{best + 1} takes just as long and costs 128 MiB more."
    if cap == 500:
        msg += " w4 exceeds the cap by 12 MiB."
    if cap == 100:
        msg += " Even w1 exceeds the cap by 28 MiB."
    trace = (
        '<div class="instant">'
        + verdict
        + (
            " · " + str(min(cand)[0]) + " ticks · " + str(min(cand)[1]) + " MiB"
            if best
            else " · minimum 128 MiB"
        )
        + "</div>"
    )
    if not best:
        trace = trace.replace('class="instant">', 'class="instant failed">× ')
    return trace + pair(
        col(
            "Batch costs",
            join(marks),
            "● Frontier · ○ Dominated · × Over cap · Ring = best",
        ),
        col(verdict, tab(["Width", "Ticks", "MiB", "Cap"], records), msg),
    )


def summary(cases, reuse=False):
    data = []
    for n, cap, most in cases:
        rows = list(width_costs(n, most, reuse))
        x, y = min(((a, b) for _, a, b in rows if b <= cap), default=(None, None))
        winners = ", ".join(f"w{w}" for w, a, b in rows if (a, b) == (x, y))
        data.append(
            [
                f"w1–w{most}" if reuse else n,
                cap,
                winners or "None",
                x if winners else "—",
                y or "—",
            ]
        )
    return (
        '<div class="print">'
        + tab(
            [
                "Widths tried" if reuse else "Photos",
                "Cap",
                "Best",
                "Repeats" if reuse else "Ticks",
                "Slots" if reuse else "MiB",
            ],
            data,
        )
        + "</div>"
    )


frontier = "A width is dominated if another costs less on one axis and no more on the other. The remaining dots form the frontier. The dashed cap includes equality."

batch_cases = [(8, 512, 8), (9, 512, 9), (8, 500, 8), (8, 1024, 8), (8, 100, 8)]

square_cases = [(8, 5, 8), (8, 4, 8), (8, 9, 9), (8, 1, 8)]


def lanes(w):
    return col(
        f"Block width {w}",
        grid(
            range(math.ceil(10 / w)),
            range(w),
            lambda b, t: (
                ok(w * b + t) if w * b + t < 10 else warn("× " + str(w * b + t))
            ),
            "b ↓<br>t →",
        ),
        f"{math.ceil(10 / w) * w} lanes launched · {math.ceil(10 / w) * w - 10} idle",
    )


def cover(budget):
    ids = range(8)

    def mark(i, need, keep):
        return hi("●") if i in need else warn("+") if i in keep else "·"

    return col(
        "Budget 0 · cover"
        if not budget
        else "Budget 65,536 · enough for an exact result",
        horizontal(
            ids,
            [
                ("Sum", [mark(i, range(4), ids if not budget else []) for i in ids]),
                ("X", [mark(i, [0, 2], [4, 6] if not budget else []) for i in ids]),
            ],
        ),
    )


def pipeline(overlap):
    ev = range(12)

    def row(v):
        return [
            next(
                (
                    hi(k) if k == 1 else ok(k)
                    for k in range(4)
                    if (k if overlap else k * 3) + v == t
                ),
                "·" if t < (6 if overlap else 12) else gap,
            )
            for t in ev
        ]

    return col(
        "Overlap · 6 ticks" if overlap else "Blocking · 12 ticks",
        horizontal(ev, [(s, row(i)) for i, s in enumerate(["D", "S", "R"])], "Tick"),
    )


def memory(name, events):
    total = 0
    values = []
    for e in events:
        total += 1 if e[0] == "W" else -1
        values.append(total)
    peak = max(values)
    return col(
        name + " · " + str(peak * 64) + " B",
        horizontal(
            range(8),
            [("Event", events), ("Live", [hi(v) if v == peak else v for v in values])],
            "Step",
        ),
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


def demand(i):
    ids = range(8)
    return col(
        f"Request Out[{i}]",
        at(
            ids,
            [
                (l, [j for j in ids if abs(j - i) <= k])
                for k, l in enumerate(["Out", "Mid", "X"])
            ],
            "Index",
        ),
    )


def prefix(even):
    return col(
        "Even columns only" if even else "Full rows",
        grid(
            range(4),
            range(4),
            lambda i, j: gap if j > i else warn("×") if even and j % 2 else hi("●"),
            "i ↓<br>j →",
        ),
        "Row 2 needs {0, 2}. Its count is 2."
        if even
        else "Row 2 needs {0, 1, 2}. Its count is 3.",
    )


def requesters(first, last, right):
    def row(d):
        outputs = [i for i in range(first, last + 1) if i // 4 == d]
        needs = {j for i in outputs for j in range(i - 1, i + right + 1) if 0 <= j < 8}
        return [f"D{d} needs"] + [
            "·" if j not in needs else ok("●") if j // 4 == d else sel(f"D{1 - d}")
            for j in range(8)
        ]

    return tab(
        ["X", *range(8)],
        [["Owner"] + ["D0"] * 4 + ["D1"] * 4, row(0), row(1)],
        "strip requests",
    )


requestkey = legend(
    ("● Local", "ok"), ("D0 or D1 · remote sender", "sel"), ("· Unused", "")
)


def example_parameters():
    return study(
        "When does the chain close?",
        "For N positive, each U[i] with i > 0 must precede U[i−1]. When N ≥ 3 there is one more requirement. U[0] must precede U[N−1].",
        pair(
            col("N = 2 · open chain", sequence("U1", "U0"), "No closing rule applies."),
            col(
                "N = 3 · cycle",
                sequence("U2", "U1", "U0", warn("U2")),
                "The last arrow returns to the start.",
            ),
        ),
        "A cycle witness gives one failing size. Here the guard itself tells us that every size from three onward fails.",
        "With the guard changed to N ≥ 5, which of sizes 3, 4, 5 and 6 fail?",
        ("5 and 6", "All four", "Only 5"),
        "5 and 6",
        "At 3 and 4 only the open chain remains. At 5 and 6 the wrap edge closes the cycle.",
    )


def example_demand():
    return study(
        "How far back does one output reach?",
        "Each Out[i] needs Mid at i−1, i and i+1. Each Mid uses the same neighbourhood in X. Only indices 0 through 7 exist. Read the required dots from top to bottom.",
        demand(3) + demand(0),
        "Each step adds one position on either side until it reaches an endpoint. Out[3] needs five inputs. Out[0] needs three.",
        "How many distinct X inputs does Out[6] need?",
        ("Three", "Five", "Four"),
        "Four",
        "The radius is two. Positions 4 through 7 exist and 8 does not.",
    )


def example_precision():
    return study(
        "What stays just in case?",
        "Only Sum[3] is requested. Each sum uses its predecessor. Even positions also read X. The budget sets a limit on internal search steps. The larger setting lets this search finish. Stopping early can retain extra points, but it never discards needed ones.",
        cover(0)
        + cover(1)
        + legend(
            ("● Needed", "hi"), ("+ Extra relative to exact", "warn"), ("· Skipped", "")
        ),
        "Compare the rows. The zero-budget run also retains Sum[4] through Sum[7] and X[4] and X[6]. Tracing back from Sum[3] or checking the exact run proves they are extra. The cover alone cannot tell us.",
        "Now request Sum[5]. Which is the last X entry that the exact computation needs?",
        ("X[5]", "X[4]", "X[6]"),
        "X[4]",
        "Trace Sum[5] back to Sum[0]. Only the even sums read X, at indices 4, 2 and 0. The predecessor chain never reaches Sum[6].",
    )


def example_memory():
    return study(
        "How deep can the queue be?",
        "Decoding D adds a 128 MiB photo. Resize R consumes the oldest photo and frees it. Fill the queue to depth k, then admit another photo only after a resize frees space. Drain the queue at the end.",
        lifetime(
            "Four photos · depth 2", ["D0", "D1", "R0", "D2", "R1", "D3", "R2", "R3"]
        )
        + tab(
            ["Depth k", "Peak MiB", "256 MiB cap"],
            [[i, 128 * i, ok("Fits") if i <= 2 else warn("Over")] for i in range(1, 5)],
        ),
        "Two photos fit exactly. At step 2 the queue drops to one live photo, leaving room for D2. The live count is measured after each event.",
        "Now each photo needs 96 MiB. With a 300 MiB cap, what is the largest depth for four photos?",
        ("Four", "Two", "Three"),
        "Three",
        "Three use 288 MiB. A fourth would push the peak to 384 MiB.",
    )


def example_reuse():
    return study(
        "Who reads the original before it changes?",
        "Decode fills a buffer. Preview and Tint both require its original pixels. Tint may reuse the buffer only if Preview finishes first.",
        pair(
            col(
                "Safe reuse",
                sequence("Decode", ok("Preview"), "Tint"),
                "Preview reads the original. Tint overwrites it afterwards.",
            ),
            col(
                "Unsafe reuse",
                sequence("Decode", warn("Tint"), warn("Preview")),
                "Preview would see tinted pixels.",
            ),
        )
        + tab(
            ["Required order", "Safe reuse", "Unsafe reuse"],
            [
                ["Decode before both", ok("✓ Yes"), ok("✓ Yes")],
                ["Preview before Tint", ok("✓ Yes"), warn("× No")],
            ],
        ),
        "Both orders let Decode finish first. Reusing the buffer adds a second requirement, Preview → Tint. Moving Tint earlier breaks that rule.",
        "If Tint writes to a new buffer, which of these orders are safe?",
        ("Both orders", "Only the second", "Only the first"),
        "Both orders",
        "Tint leaves the original intact. Both orders place Decode before its readers.",
    )


def example_storage():
    return study(
        "Will the slot survive the final read?",
        "Version 0 is written at time 0 and read at time 4. A new version arrives every three ticks. With two slots, version v uses slot v mod 2. Follow the writes and the first read R0.",
        horizontal(
            range(7),
            [("Slot 0", ["W0", "·", "·", warn("W1"), warn("R0"), "·", "W2"])],
            "Tick",
        ).join(["<h3>One slot · read fails</h3>", ""])
        + col(
            "Two slots · read succeeds",
            horizontal(
                range(7),
                [
                    ("Slot 0", ["W0", "·", "·", "·", hi("R0"), "·", "W2"]),
                    ("Slot 1", ["·", "·", "·", sel("W1"), "·", "·", "·"]),
                ],
                "Tick",
            ),
        )
        + note(
            "With two slots W1 goes to slot 1. With one slot it destroys version 0 at t = 3, before R0 can use it."
        ),
        "A slot must hold its value until the last read finishes. With two slots the overwrite at time 6 is late enough.",
        "Keep two slots, but write a new version every two ticks. What is the last safe integer tick for R0, with ties forbidden?",
        ("4", "1", "3"),
        "3",
        "W1 at tick 2 uses slot 1. W2 at tick 4 reuses slot 0. Read by tick 3 to avoid a tie.",
    )


def example_objectives():
    return study(
        "Can a weight of 100 lose?",
        "D0 through D3 run at ticks 0 through 3. The banner may share a tick. The preview gap is its distance from D0. The reveal gap is its distance from D3. Smaller is better.",
        horizontal(range(4), [("Photo", [f"D{i}" for i in range(4)])], "Tick")
        + tab(
            ["Banner tick", "Preview gap", "Reveal gap", "Two tiers", "One sum"],
            [
                [
                    i,
                    i,
                    3 - i,
                    hi(f"({i}, {100 * (3 - i)})")
                    if i == 0
                    else f"({i}, {100 * (3 - i)})",
                    hi(3) if i == 3 else i + 100 * (3 - i),
                ]
                for i in range(4)
            ],
        )
        + note(
            "Two tiers compare (preview, 100 × reveal) from the left. One sum adds those same two terms. Each highlighted value wins in its column."
        ),
        "Only tick 0 minimizes the first tier. The second tier gets no tie to break. Adding both terms into a single score instead selects tick 3.",
        "If the reveal weight drops to 1 in the sum, how many ticks tie for best?",
        ("Four", "One", "Two"),
        "Four",
        "Every position between the two photos has total distance 3.",
    )


def example_frontier():
    return study(
        "Which width is fastest under the cap?",
        "Width w runs up to w photos per batch. A batch takes two ticks and reserves 128 MiB per lane. Minimize ticks, then memory, within budget.",
        note(
            "Eight photos at w2 split into 2 + 2 + 2 + 2. Four batches cost 8 ticks. Two lanes reserve 256 MiB."
        )
        + variants(
            *[(f"{n} photos · {cap} MiB", costs(n, cap)) for n, cap, m in batch_cases]
        )
        + summary(batch_cases)
        + '<div class="print">For nine photos, w3 and w4 each need three batches. w3 uses less memory.</div>',
        frontier,
        "For ten photos under 512 MiB, which width wins?",
        ("w2", "w4", "w3"),
        "w4",
        "w4 takes three batches or six ticks. w3 takes eight ticks and w2 takes ten. Wider choices exceed the cap.",
        invite="Before switching, predict the fastest batch that fits.",
    )


def example_budget():
    return study(
        "Can one byte break the schedule?",
        "N vectors each occupy 16N bytes. The fixed pool must fit N from 1 through 4. At N = 4 each W creates a 64-byte vector. Its matching R reads and frees it. Live counts vectors after each event. Dark cells mark the peak.",
        tab(
            ["Peak bytes", "N = 1", "N = 2", "N = 3", "N = 4"],
            [["All writes first", 16, 64, 144, 256], ["In pairs", 16, 32, 48, 64]],
            "peaks",
        )
        + note(
            "All writes first · N live vectors use N × 16N bytes. In pairs · one live vector uses 16N bytes."
        )
        + memory("N = 4 · in pairs", ["W0", "R0", "W1", "R1", "W2", "R2", "W3", "R3"])
        + tab(
            ["Pool", "Peak", "Spare", "Result"],
            [
                ["64 B", "64 B", "0 B", ok("Fits")],
                ["63 B", "64 B", "−1 B", warn("Over")],
            ],
        ),
        "One live vector is the lower bound. Pairing each write with its read reaches it. No schedule can recover the missing byte.",
        "If each vector now takes 24N bytes, what is the largest N that fits a 64-byte pool in paired order?",
        ("2", "3", "4"),
        "2",
        "One live vector needs 48 bytes at N = 2. At N = 3 it needs 72 bytes, already too large.",
    )


def example_rust():
    return study(
        "Which sum is ready now?",
        "A suffix sum X[i] adds input A[i] to X[i+1]. Use zero just beyond the right edge. Each row shows the stored outputs after one callback. The loop counter t increases while i = −t decreases.",
        horizontal(
            range(4),
            [("Input", [1, 2, 3, 4])]
            + [
                (
                    f"t = {k}",
                    [
                        gap
                        if i < -k
                        else hi(sum(range(i + 1, 5)))
                        if i == -k
                        else ok(sum(range(i + 1, 5)))
                        for i in range(4)
                    ],
                )
                for k in range(-3, 1)
            ],
            "Index",
        )
        + legend(("Just stored", "hi"), ("Ready", "ok"), ("Waiting", "gap"))
        + note(
            "At t = −2, write index 2. Add A[2] = 3 to the ready value X[3] = 4 to get 7."
        ),
        "The bounds and the negation determine the visit order. The callback computes the values. A waiting cell has no result yet.",
        "With five inputs, starting at t = −4, which index is written second?",
        ("3", "1", "4"),
        "3",
        "The first counter value −4 gives index 4. The next is −3 and negating it gives index 3.",
    )


def example_c():
    return study(
        "When can a count be a loop bound?",
        "Rows i run down and columns j across. In the triangle, 0 ≤ j ≤ i. A loop starting at 0 with step 1 and stop equal to the count assumes columns 0, 1, 2 and so on with no gaps.",
        pair(prefix(False), prefix(True))
        + legend(("● Visit", "hi"), ("× Removed", "warn"), ("Outside", "gap"))
        + tab(
            ["Row 2", "First", "Second"],
            [["Required", 0, hi(2)], ["Count loop", 0, warn(1)]],
        ),
        "The even-column edit leaves a hole. The required columns must run from zero through count−1 without gaps. A loop with step 2 and bound j ≤ i would cover these visits.",
        "A different row contains columns 1, 2, 3. If a loop visits 0 through count−1, which column does it miss?",
        ("3", "None", "0"),
        "3",
        "The count is 3, so the loop visits 0, 1 and 2. Even a gap-free row must start at zero for this rule.",
    )


def example_cuda():
    return study(
        "Which lanes are launched but idle?",
        "Rows give block b and columns give thread t. Each address is width × b + t. Ten elements occupy addresses 0 through 9.",
        pair(lanes(4), lanes(5))
        + legend(("Address stored", "ok"), ("× Guarded out", "warn")),
        "The two launches cover the same ten elements exactly once. Width four launches two extra lanes. The upper-bound guard keeps them from writing beyond the array.",
        "How many lanes would be idle at width seven?",
        ("Two", "Four", "Zero"),
        "Four",
        "Two blocks launch fourteen lanes. Addresses 10 through 13 are outside the array.",
    )


def example_shards():
    return study(
        "Which way must each word travel?",
        "Each device computes Y at its own input indices. Every Y[i] needs X[i] and the neighbours that exist. Below the owner row, read across each requesting device. The divider splits the two devices.",
        requesters(0, 7, 1)
        + requestkey
        + note(
            "Y[3] on D0 needs X[4] from D1. Y[4] on D1 needs X[3] from D0. Arrows below go from sender to receiver."
        )
        + pair(
            col("Send X[4]", sequence("D1", hi("X[4]"), "D0")),
            col("Send X[3]", sequence("D0", hi("X[3]"), "D1")),
        ),
        "At the partition boundary each device needs one remote word. Read the missing relation as a request, then find the source using ownership.",
        "Move the split so D0 owns 0 through 4 and D1 owns 5 through 7. Which words travel?",
        ("X[4] to D0, X[3] to D1", "X[5] to D0, X[4] to D1", "X[4] to D0, X[5] to D1"),
        "X[5] to D0, X[4] to D1",
        "The outputs move with their centre words. Y[4] now needs X[5] from D1 and Y[5] needs X[4] from D0.",
    )


def example_events():
    return study(
        "Where do six ticks go?",
        "Decode (D), send (S) and resize (R) four photos in that order. Each stage can serve one photo per tick. The numbers are photo IDs. Follow photo 1, filled dark green.",
        pipeline(False)
        + pipeline(True)
        + legend(
            ("Photo 1", "hi"),
            ("Other photo", "ok"),
            ("· Idle", ""),
            ("Finished", "gap"),
        ),
        "Blocking makes D wait for the preceding R. Remove that cross-photo rule and D, S and R can all work at tick 2. Every photo still passes through three stages.",
        "With five photos and the same overlap rule, how many ticks are needed?",
        ("Fifteen", "Seven", "Six"),
        "Seven",
        "The pipeline takes three ticks for the first photo and one for each of the four remaining photos.",
    )


def example_footprints():
    return study(
        "How many words does one tile need?",
        "Each Y[i] reads X[i], X[i+1] and the same Bias word. Group eight outputs in tiles of three. Count distinct words separately inside each tile.",
        horizontal(
            range(9),
            [
                (
                    f"Tile {k}",
                    [
                        hi("◆")
                        if i in (3, 6) and 3 * k <= i <= 3 * k + 3
                        else ok("●")
                        if 3 * k <= i <= 3 * k + 3
                        else "·"
                        for i in range(9)
                    ],
                )
                for k in range(3)
            ],
            "X",
        )
        + legend(("● Needed", "ok"), ("◆ Shared boundary", "hi"))
        + tab(
            ["Tile", "Outputs", "X words", "Bias", "Total"],
            [
                [0, "0–2", 4, 1, "<b>5</b>"],
                [1, "3–5", 4, 1, "<b>5</b>"],
                [2, "6–7", 3, 1, 4],
            ],
        ),
        "Three neighbouring outputs share input words. They need four distinct X entries plus one Bias. The shorter final tile needs just four words in total.",
        "At width five, how many distinct words does the largest tile need?",
        ("Six", "Seven", "Eight"),
        "Seven",
        "Five consecutive outputs span six X words and one shared Bias.",
    )


def example_recomputation():
    return study(
        "How much work buys one fewer slot?",
        "Make eight outputs. Each output i reads Mid[i] and Mid[i+1]. Tiles run one at a time and discard their squares. ◆ marks a square computed twice.",
        '<section class="repeat-map">'
        + repeated_squares(4)
        + repeated_squares(3)
        + "<p>Going from width 4 to 3 saves one slot and repeats one more square.</p></section>"
        + '<section class="budget"><h3>Which width fits?</h3>'
        + "<p>At w4 a tile makes up to four outputs. Each tile needs one more slot than its output count. Minimize repeats, then slots.</p></section>"
        + variants(
            *[
                (f"{cap} slot" + ("s" if cap != 1 else ""), costs(n, cap, True, limit))
                for n, cap, limit in square_cases
            ]
        )
        + summary(square_cases, True)
        + '<p class="print">With nine slots we also try w9. It ties w8 because the row ends after eight outputs.</p>',
        "w4 dominates w5. Both repeat one square, but w4 needs one fewer slot.",
        "With nine outputs and five slots, which width wins?",
        ("w3", "w2", "w4"),
        "w3",
        "w3 gives tiles of 3, 3, 3. w4 gives 4, 4, 1. Both repeat two squares, but w3 needs four slots and w4 needs five. w2 repeats four squares.",
        trace="w3\u2002 3 + 3 + 3\u2002 ·\u2002 w4\u2002 4 + 4 + 1",
    )


def example_streaming():
    return study(
        "When can the square be discarded?",
        "Each sum U[i] uses consecutive squares M[i] and M[i+1]. Scan down column 2 for readers of M[2]. Scan across row 2 for the inputs to U[2].",
        grid(
            range(5),
            range(6),
            lambda i, j: (
                hi("◆")
                if i == j == 2
                else sel("●")
                if (i, j) in [(1, 2), (2, 3)]
                else ok("●")
                if j in (i, i + 1)
                else "·"
            ),
            "U ↓<br>M →",
        )
        + legend(
            ("● Read", "ok"), ("Other traced reads", "sel"), ("◆ U[2] reads M[2]", "hi")
        )
        + note("M[2] feeds U[1] and U[2]. The inputs to U[2] are M[2] and M[3].")
        + col(
            "Two alternating slots · contents after each event",
            horizontal(
                ["M0", "M1", "U0", "M2", "U1", "M3", hi("U2"), "M4"],
                [
                    (
                        "Slot 0",
                        [
                            "M0",
                            "M0",
                            "M0",
                            ok("M2"),
                            ok("M2"),
                            ok("M2"),
                            hi("M2"),
                            ("M4", "reuse"),
                        ],
                    ),
                    ("Slot 1", ["·", "M1", "M1", "M1", "M1", "M3", "M3", "M3"]),
                ],
                "Event",
            ),
            "M2 means M[2]. Even indices use slot 0 and odd ones slot 1. In this table green follows M2 from its write until U2 reads it for the last time. M4 marks safe reuse of slot 0.",
        ),
        "Move M4 one event earlier and U2 reads the wrong square. Reuse is safe only after the final reader finishes.",
        "Now U[i] reads M[i] through M[i+2] in increasing sum order. Keep M[j] in slot j mod 3. Which later write first replaces M[2], and after which last reader?",
        ("M[4] after U[2]", "M[5] after U[2]", "M[5] after U[1]"),
        "M[5] after U[2]",
        "M[2] and M[5] both use slot 2. U[0], U[1] and U[2] need M[2]. The last of them must finish before M[5] replaces it.",
        trace="Slot 2\u2002 M2 stored → U2 reads M2 → M5 replaces M2",
    )


def example_distributed():
    return study(
        "Which extra neighbour crosses the split?",
        "Compute Y[1] through Y[6] beside their centre words X[i]. Both versions read the centre and the left neighbour. Only the centred filter adds the right neighbour. The divider shows where ownership changes.",
        col(
            "Centre and left",
            requesters(1, 6, 0),
            "D1 needs X[3] from D0 for Y[4]. D0 has every word it needs.",
        )
        + col(
            "Centre, left and right",
            requesters(1, 6, 1),
            "D1 still needs X[3]. D0 now also needs X[4].",
        )
        + requestkey
        + col(
            "Additional transfer for the centred filter",
            sequence("D1", hi("X[4]"), "D0"),
            "Y[3] now reads one word to the right of X[3].",
        ),
        "The centred filter requires one word in each direction. Repeating a read on the same receiving device does not add another distinct word.",
        "Keep the split. Outputs 2 through 6 now read X[i−2] and X[i]. Which words must travel?",
        ("X[2] and X[3] to D1", "X[4] and X[5] to D0", "Only X[3] to D1"),
        "X[2] and X[3] to D1",
        "Y[4] and Y[5] on D1 reach back across the split. Y[6] reads X[4] locally. D0 never looks right.",
    )
