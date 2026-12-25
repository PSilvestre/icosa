"""Worked examples for foundations."""

from ._layout import (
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


def tri(pts, fn):
    return grid(
        range(5),
        range(5),
        lambda i, j: fn(i, j) if (i, j) in pts else gap,
        "i ↓<br>j →",
    )


def scans(hi_i, hi_j):
    pts = [(i, j) for i in range(hi_i + 1) for j in range(hi_j + 1) if i + j <= 4]

    def side(swap):
        def time(p):
            return p[::-1] if swap else p

        ordered = sorted(pts, key=time)
        last = ordered[-1]

        def val(i, j):
            rank = ordered.index((i, j))
            if (i, j) == last:
                return hi(str(rank) + " ✓")
            if (i, j) == (0, 0):
                return sel(rank)
            return rank

        return col(
            "By column · [j, i]" if swap else "By row · [i, j]",
            tri(pts, val),
            f"Last pixel <b>P{xy(*last)}</b> → Time{xy(*time(last))}",
        )

    last = max(pts)
    end = max((j, i) for i, j in pts)
    return pair(side(False), side(True)) + note(
        "Both clocks finish at [4,0]. Swapping the coordinates changes which pixel gets that time."
        if last == end
        else f"The clocks now end at different times. The final row is {last[0]} and the final column is {end[0]}."
    )


def blur(x):
    readers = [i for i in range(5) if x in (i, i + 1)]
    inputs = set(readers + [i + 1 for i in readers])
    return col(
        f"Edit X[{x}]",
        grid(
            range(5),
            range(6),
            lambda i, j: (
                hi("◆")
                if j == x and i in readers
                else (ok("●") if i in readers else "○")
                if j in [i, i + 1]
                else gap
            ),
            "A ∖ X",
        ),
        "Recompute "
        + ", ".join(f"A[{i}]" for i in readers)
        + ". Fetch "
        + ", ".join(f"X[{i}]" for i in sorted(inputs))
        + ".",
    )


def pathset(extra):
    return grid(
        "AB", "AB", lambda i, j: hi("✓") if i == j else warn("+") if extra else "·", "→"
    )


def tilecase(tile, lane):
    return col(
        f"Query T{xy(tile, lane)}",
        grid(
            range(5),
            range(-2, 2),
            lambda i, j: (
                warn("×")
                if i == 4 and j == tile and lane == 4
                else gap
                if i == 4
                else hi(j * 4 + i)
                if (j, i) == (tile, lane)
                else j * 4 + i
            ),
            "Lane ↓<br>Tile →",
        ),
        "Pixel " + str(tile * 4 + lane)
        if lane < 4
        else "× Lane 4 is outside 0–3. No pixel maps here.",
    )


def lastwrite(t):
    return [f"Read at {t}"] + [
        hi("R")
        if t == i
        else sel("W" + str(i // 2))
        if i == t - 1
        else "W" + str(i // 2)
        if i % 2 == 0
        else "·"
        for i in range(6)
    ]


def stepviz(k):
    return col(
        f"Stride {k} · {3 * (8 // k + 1)} candidates · {3 * (8 // k + 1) - int(4 % k == 0)} kept",
        grid(
            range(3),
            range(9),
            lambda i, j: "·" if j % k else warn("×") if (i, j) == (1, 4) else ok("●"),
            "i ↓<br>j →",
        ),
    )


def hull():
    a = [
        '<svg viewBox="0 -29 310 323" role="img" aria-label="Three corners span a triangle inside a four by four grid. Six lattice points are outside the triangle."><path d="M40 251V20H271V251Z" stroke="#647979" stroke-dasharray="4 3" fill="none"/><path d="M40 251V20L271 251Z" fill="#dbefe6" stroke="#006151" stroke-width="2.5"/>'
    ]
    for i in range(4):
        a.append(
            f'<text x="{36 + i * 77}" y="276">{i}</text><text x="15" y="{256 - i * 77}">{i}</text>'
        )
        for j in range(4):
            x, y = 40 + i * 77, 251 - j * 77
            if (i, j) in [(0, 0), (0, 3), (3, 0)]:
                a.append(
                    f'<rect x="{x - 6}" y="{y - 6}" width="12" height="12" fill="#132e32"/>'
                )
            elif i + j <= 3:
                a.append(f'<circle cx="{x}" cy="{y}" r="5" fill="#006151"/>')
            else:
                a.append(
                    f'<path d="M{x - 5} {y - 5}l10 10m0 -10l-10 10" stroke="#922e16" stroke-width="2"/>'
                )
    a.append(
        '<circle cx="271" cy="20" r="13" fill="none" stroke="#922e16" stroke-width="2.3"/><text x="283" y="-6" text-anchor="end" style="fill:#922e16;font-weight:bold">[3,3] · sum 6</text>'
    )
    return (
        join(a) + '<text x="8" y="12">j ↑</text><text x="277" y="290">i →</text></svg>'
    )


def example_sites():
    return study(
        "Where do the new visits land?",
        "For each row i = 0, 1, 2 visit every integer column j from zero up to the width, excluding the width itself. Increase the width from four to five.",
        grid(
            range(3),
            range(5),
            lambda i, j: hi("+1") if j == 4 else ok("●"),
            "i ↓<br>j →",
        )
        + legend(("● 12 original visits", "ok"), ("+1 New in each row", "hi"))
        + note(
            "Columns j →. The original loop stops before j = 4. The wider loop includes [0,4], [1,4] and [2,4]."
        ),
        "There are still three rows. One new column adds three visits, bringing the count to 15.",
        "With three rows and width 7, what are the last column and total visit count?",
        ("6 and 21", "7 and 24", "6 and 18"),
        "6 and 21",
        "The upper bound 7 is excluded. Columns 0 through 6 give seven visits per row and 21 in total.",
    )


def example_spaces():
    return study(
        "Can the second crop fill this gap?",
        "The target is X[0] through X[5]. Crop A covers the first three pixels. Crop B covers indices 4 and 5. Only its space name changes.",
        horizontal(
            range(6),
            [
                ("B in X", [ok("A")] * 3 + [warn("×")] + [hi("B")] * 2),
                ("B in Y", [ok("A")] * 3 + [warn("×")] * 3),
            ],
            "Index",
        )
        + legend(("× Missing X pixel", "warn"), ("A covers", "ok"), ("B covers", "hi")),
        "Renaming B leaves its indices intact, but Y[4] and Y[5] cannot cover X points. One missing pixel becomes three.",
        "If both crops are in X and B also covers index 3, how many X points are missing?",
        ("Three", "One", "Zero"),
        "Zero",
        "The union now covers all six positions.",
    )


def example_strides():
    return study(
        "Which strides hit the damaged pixel?",
        "Rows i run down and columns j across. Sample from column 0 with each stride. Discard pixel [1,4] if it is sampled.",
        join(stepviz(s) for s in [2, 3, 4])
        + legend(("● Keep", "ok"), ("× Remove", "warn"), ("· Skip", "")),
        "Strides three and four each start with nine visits. Of those two, only stride four samples column 4, so their final counts are nine and eight.",
        "At stride one, how many visits remain?",
        ("27", "26", "24"),
        "26",
        "Nine columns per row give 27 candidates. Just one is removed.",
    )


def example_relations():
    return study(
        "How far does a pixel edit travel?",
        "Each average A[i] reads X[i] and X[i+1]. Start in the edited input column. A diamond identifies an affected row. Follow that row across to collect both inputs.",
        pair(blur(2), blur(0))
        + legend(
            ("◆ Edited read", "hi"),
            ("● Fetch too", "ok"),
            ("○ Other read", ""),
            ("No read", "gap"),
        ),
        "The edited column gives the preimage of the edit. The union of the highlighted rows gives the inputs for recomputing those averages.",
        "Which average changes if you repaint X[5]?",
        ("A[4] and A[5]", "Only A[3]", "Only A[4]"),
        "Only A[4]",
        "There is no A[5]. The last average reads X[4] and X[5].",
    )


def example_functions():
    return study(
        "Does dropping an input cause a collision?",
        "Input I[i] goes to bin B[3−i]. Restrict the source to i < 3. All four bins remain visible.",
        horizontal(
            range(4),
            [
                ("Before", ["I[3]", "I[2]", "I[1]", "I[0]"]),
                ("Drop I[3]", [("empty", "gap"), "I[2]", "I[1]", "I[0]"]),
                ("Move I[0]", ["I[3]", "I[2]", warn("I[1]<br>I[0]"), ("empty", "gap")]),
            ],
            "Bin",
        )
        + note(
            "Each edit starts from Before. Hatching marks empty bins. Dropping I[3] empties B[0]. Redirecting I[0] to B[2] instead creates a collision with I[1]."
        ),
        "Removing an input can leave a bin empty. Even after a collision, each input has one bin. Only the reverse lookup is ambiguous.",
        "From Before, redirect I[3] to B[1] and drop I[2]. How many bins now have a collision?",
        ("Two", "Zero", "One"),
        "Zero",
        "Moving I[3] would collide with I[2]. Dropping I[2] leaves I[3] alone in B[1], with B[0] empty.",
    )


def example_composition():
    return study(
        "What did composition forget?",
        "An output Y[0] needs two pixels on device D[0]. Arrows here mean “needs”. Follow the intermediate pixel before looking at the device alone.",
        pair(
            col(
                "Two inputs",
                sequence("Y[0]", ok("X[0]"), "D[0]")
                + sequence("Y[0]", ok("X[1]"), "D[0]"),
            ),
            col(
                "Remove X[1]",
                sequence("Y[0]", ok("X[0]"), "D[0]") + sequence(warn("× X[1] removed")),
            ),
        )
        + tab(
            ["Count", "Original", "Filtered"],
            [["Paths through X", "2", "1"], ["Distinct Y → D pairs", "1", "1"]],
        ),
        "Both paths end at D[0]. A set of endpoint pairs loses the distinction between one route and two.",
        "Keep both original paths and add Y[0] → X[2] → D[1]. How many paths and distinct Y → D pairs remain?",
        ("3 paths, 3 pairs", "3 paths, 2 pairs", "2 paths, 2 pairs"),
        "3 paths, 2 pairs",
        "All three intermediate pixels count as paths. The first two share one endpoint D[0]. The new path adds D[1].",
    )


def example_products():
    return study(
        "What does fixing one coordinate keep?",
        "Every pair satisfies 0 ≤ i ≤ j < 4. Rows are sources A[i]. Columns are targets B[j]. Wrap each pair, keep only rows with i = 1, then unwrap.",
        grid(
            range(4),
            range(4),
            lambda i, j: gap if j < i else hi("✓") if i == 1 else "○",
            "i ∖ j",
        )
        + legend(("✓ Kept pair", "hi"), ("○ Other valid pair", ""), ("Excluded", "gap"))
        + tab(
            ["Pair", "Wrap and fix i = 1", "Unwrap"],
            [["A[1] → B[2]", sel("[A[1] → B[2]]"), "A[1] → B[2]"]],
            "wrapdemo",
        ),
        "Wrapping treats each pair as one object. Fixing i = 1 keeps three of them. Unwrapping restores the three arrows out of A[1].",
        "How many pairs remain if you fix j = 1 instead of i = 1?",
        ("Two pairs", "One pair", "Three pairs"),
        "Two pairs",
        "Column 1 contains rows 0 and 1.",
    )


def example_powers():
    return study(
        "Which pairs did the early stop add?",
        "One step swaps A and B. Rows give the starting buffer and columns the destination. After four steps each buffer must return to itself.",
        col("Four swaps from A", sequence("A", "B", "A", "B", "A"))
        + pair(
            col(
                "Budget 0 · cover",
                pathset(True),
                "Both extra cross-pairs remain possible in the estimate.",
            ),
            col(
                "Default budget 4,096 · exact here",
                pathset(False),
                "Only the two return paths remain.",
            ),
        )
        + legend(("✓ Exact path", "hi"), ("+ Extra pair", "warn"), ("· Excluded", "")),
        "The budget limits the solver’s internal work across path lengths. The default 4,096 is independent of the four swaps. A cover can include extra pairs, but it contains every real one. After four swaps only A → A and B → B are real.",
        "After five swaps the zero-budget cover still keeps all four pairs. Which pairs are extra?",
        ("A → B and B → A", "None", "A → A and B → B"),
        "A → A and B → B",
        "Five swaps end in the opposite buffer. The two return pairs are impossible at odd lengths.",
    )


def example_formulas():
    return study(
        "Did the loop vanish, or did the model stop?",
        "The original rule is j = S × i. The model contains only the cases S = 2 and S = 3. Columns are iterations i and the entries are j.",
        horizontal(
            range(4),
            [
                ("S = 2", [0, 2, 4, 6]),
                ("S = 3", [0, 3, 6, 9]),
                ("S = 4", [warn("×")] * 4),
            ],
            "i",
        )
        + note(
            "× No encoded case for stride 4. The original rule would give 0, 4, 8 and 12."
        ),
        "The model returns an empty set for stride four because its guard admits only two and three. That is a limit of the model.",
        "At S = 5 and i = 2, what do the original rule and the model give?",
        ("Both give no point", "10 and no point", "10 and 10"),
        "10 and no point",
        "The original rule gives 5 × 2 = 10. The model admits only 2 and 3, so neither guard fires.",
    )


def example_projection():
    return study(
        "Where did half the points go?",
        "A pair P[bin, i] puts iteration i in bin floor(i / 2). Rows give the bin. Columns give i. Projecting out i keeps each distinct bin once.",
        grid(
            range(3),
            range(6),
            lambda b, i: hi("●") if i // 2 == b else "·",
            "bin ↓<br>i →",
        )
        + tab(
            ["Bin", "Iterations i", "After projection"],
            [[b, f"{2 * b}, {2 * b + 1}", sel(f"[{b}]")] for b in range(3)],
        ),
        "Six pairs become three distinct bins. Each occupied row contributes once, regardless of how many dots it holds.",
        "How many bins remain when you add iteration 6?",
        ("Three", "Seven", "Four"),
        "Four",
        "Iteration 6 belongs to bin 3, which was empty.",
    )


def example_division():
    return study(
        "Is this lane a valid address?",
        "Columns give tile number. Rows give lane. Each cell holds its original pixel index. Divide by 4 and round down to get the tile. The remainder is always 0–3.",
        pair(tilecase(-1, 3), tilecase(0, 4))
        + note(
            "For T[−1,3], 4 × (−1) + 3 = −1. For T[0,4], the lane is illegal even though the arithmetic gives 4. Pixel 4 is at T[1,0]."
        ),
        "A reverse lookup needs a valid tile and lane. Reconstructing a number alone does not establish membership.",
        "Extend the grid to the left. Which tile and lane hold pixel −9?",
        ("T[−3,3]", "T[−3,1]", "T[−2,−1]"),
        "T[−3,3]",
        "The floor of −9/4 is −3. Adding lane 3 to −12 gives −9.",
    )


def example_extrema():
    return study(
        "Which pixel does each scan visit last?",
        "Visit the triangle i + j ≤ 4. The rows i run down, columns j run right. Numbers are visit ranks starting at 0. Read a time pair from the left, breaking ties with its second value.",
        variants(
            ("Full triangle", scans(4, 4)),
            ("i ≤ 2", scans(2, 4)),
            ("j ≤ 2", scans(4, 2)),
        )
        + legend(("□ First", "sel"), ("✓ Last", "hi"), ("Outside the domain", "gap")),
        "Column time [c,r] means pixel P[r,c]. Exchange the coordinates to get back to the original row and column.",
        "If j ≤ 1 and all five rows remain, which pixel ends the column scan?",
        ("P[1,3]", "P[3,1]", "P[4,0]"),
        "P[3,1]",
        "The last column is 1. Its largest valid row is 4 − 1 = 3.",
        invite="Before switching, predict the last pixel in each scan.",
    )


def example_context():
    return study(
        "Where do the guards disagree?",
        "A accepts 0 through 4. B accepts 1 through 5. Check every integer in the scope −2 through 6.",
        horizontal(
            range(-2, 7),
            [
                (l, [hi("●") if i in s else "·" for i in range(-2, 7)])
                for l, s in [("A", range(5)), ("B", range(1, 6))]
            ]
            + [("Diff", [warn("×") if i in (0, 5) else "·" for i in range(-2, 7)])],
            "i",
        )
        + legend(("● Accepted", "hi"), ("× Exactly one accepts", "warn")),
        "X[0] belongs only to A. X[5] belongs only to B. One counterexample disproves equivalence, but a single sample does not count all failures.",
        "Change B to accept 2 through 6. In the same scope, how many differences remain?",
        ("Two", "Four", "Three"),
        "Four",
        "A alone accepts 0 and 1. B alone accepts 5 and 6. Both accept the three points in between.",
    )


def example_hulls():
    return study(
        "Which corner does the box invent?",
        "The three observations are [0,0], [0,3] and [3,0]. Compare the convex hull with a box that keeps the two coordinate bounds independently.",
        pair(
            hull(),
            col(
                "Count the integer points",
                tab(
                    ["Mark", "Meaning", "Count"],
                    [
                        ["■", "Given", 3],
                        ["●", "Added by hull", 7],
                        ["×", "Box only", 6],
                    ],
                ),
                "The solid triangle has 10 integer points. The dashed box has 16. The axes meet at [0,0].",
            ),
        ),
        "The hull’s edge is i\xa0+\xa0j\xa0=\xa03. Its seven added points obey the limit. The box also admits [3,3], whose sum is 6.",
        "Move the two outer vertices to [0,2] and [2,0]. Shrink both box bounds to 2. Which region contains [2,1]?",
        ("Box only", "Both", "Neither"),
        "Box only",
        "The point meets both separate bounds, yet its sum is 3. The new diagonal requires i + j ≤ 2.",
    )


def example_quasi():
    return study(
        "Which pixels share a header?",
        "For pixels −6 through 6, the header is floor(i / 3). Read each row from left to right. The cells list all pixels in that group.",
        tab(
            ["Header", "First", "Next", "Last"],
            [
                [
                    i,
                    *[
                        hi(3 * i + j)
                        if i == -1
                        else sel(3 * i + j)
                        if i == 0
                        else 3 * i + j
                        if 3 * i + j <= 6
                        else gap
                        for j in range(3)
                    ],
                ]
                for i in range(-2, 3)
            ],
        )
        + legend(("Group −1", "hi"), ("Group 0", "sel"), ("Outside the domain", "gap")),
        "Group −1 contains −3, −2 and −1. At zero the header changes to 0. The inverse returns several pixels for one header. It fails the single-output test for a function.",
        "Extend the domain to −7 through 6. Which pixels have header −3?",
        ("Empty", "{−9, −8, −7}", "{−7}"),
        "{−7}",
        "Pixels −9 and −8 would share the header but fall below the new lower bound.",
    )


def example_pieces():
    return study(
        "Can overlapping rules still define a function?",
        "The left rule returns 0 for each input up to k. The middle rule returns i for i from 0 to 3. The right rule returns 3 above 3. A dot means the rule is inactive.",
        col(
            "Full model · k = 1",
            horizontal(
                range(-1, 5),
                [
                    ("Left", [0, 0, 0, "·", "·", "·"]),
                    ("Middle", ["·", 0, 1, 2, 3, "·"]),
                    ("Right", ["·", "·", "·", "·", "·", 3]),
                    ("Result", [0, hi("0"), warn("0, 1"), 2, 3, 3]),
                ],
                "Input",
            ),
            "Dark green marks agreement at input 0. At 1 the left and middle rules disagree.",
        )
        + col(
            "Set k = 0, then remove one pair",
            horizontal(
                range(-1, 5),
                [
                    ("Full", [0, hi("0"), 1, 2, 3, 3]),
                    ("Omit 3", [0, hi("0"), 1, 2, warn("×"), 3]),
                ],
                "Input",
            ),
            "The full row is a function. Both rules give 0 where they overlap. Removing the pair at 3 leaves a hole (×).",
        )
        + legend(
            ("Rules agree", "hi"), ("0, 1 · conflict", "warn"), ("× Missing", "warn")
        ),
        "Overlapping rules can agree. Conflicting answers break uniqueness. Missing answers break coverage.",
        "In the full model with k = 2, which inputs give conflicting outputs?",
        ("Only 2", "1 and 2", "0, 1 and 2"),
        "1 and 2",
        "At zero the left and middle rules agree. At 1 and 2 they disagree.",
    )


def example_pullback():
    return study(
        "Can a bank number recover the address?",
        "For address x, store bank floor(x/2) and lane x mod 2. Each cell below is an address reconstructed as 2\xa0×\xa0bank\xa0+\xa0lane.",
        tab(
            ["Bank", "Lane 0", "Lane 1"],
            [
                [
                    i,
                    sel(2 * i) if i == 1 else 2 * i,
                    sel(2 * i + 1) if i == 1 else 2 * i + 1,
                ]
                for i in range(3)
            ],
        )
        + note(
            "The two outlined addresses share bank 1. Their lane distinguishes them."
        ),
        "A pair locates one address. Forgetting the lane turns each bank lookup into a choice between two addresses.",
        "Extend to 10 addresses. What can bank 4 denote without the lane?",
        ("Only 8", "8 or 9", "4 or 5"),
        "8 or 9",
        "Lane zero gives 8. Lane one gives 9.",
    )


def example_counting():
    return study(
        "What do self-comparisons cost?",
        "Rows are photos i. Columns are photos j. For N = 6, compare each photo with earlier photos and, initially, with itself.",
        grid(
            range(6),
            range(6),
            lambda i, j: warn("×") if i == j else ok("●") if j < i else gap,
            "i ∖ j",
        )
        + legend(("● Earlier", "ok"), ("× Remove self", "warn"), ("Later", "gap")),
        "The diagonal contains one pair per photo. Requiring j < i drops the total from 21 to 15. In general it saves N comparisons.",
        "How many pairs satisfy j < i at N = 4?",
        ("10", "6", "4"),
        "6",
        "The four rows contribute 0 + 1 + 2 + 3.",
    )


def example_extraction():
    return study(
        "Which new visit crosses the boundary?",
        "On rows 1 through 4, each visit S[i,j] reads X[i,j+1]. Keep i+j even. Change 0 ≤ j < i to 0 ≤ j ≤ i. All four new diagonal visits pass the test. Each marked cell is a read address. The pair inside names the visit that reads it.",
        grid(
            range(5),
            range(6),
            lambda i, j: (
                warn("4,4")
                if (i, j) == (4, 5)
                else gap
                if j == 5
                else hi(f"{i},{i}")
                if i > 0 and j == i + 1
                else "·"
            ),
            "Row ↓<br>Col →",
        )
        + legend(
            ("New read", "hi"),
            ("· No new read", ""),
            ("Outside", "gap"),
            ("Bad read", "warn"),
        )
        + note(
            "S[1,1] reads X[1,2]. The 5 × 5 allocation ends at column 4. Visit S[4,4] reads X[4,5], just beyond that edge."
        ),
        "A legal loop index can still generate an illegal address. Check the shifted column as well as the visit itself.",
        "With the same expanded loop, how many new diagonal reads fall outside if each reads X[i,j+2]?",
        ("Three", "One", "Two"),
        "Two",
        "Rows 3 and 4 request columns 5 and 6. Row 2 still fits at column 4.",
    )


def example_accesses():
    return study(
        "Which reader needs a guard?",
        "A[i] asks for X[i+d]. Entries are requested addresses. The allocation admits 0 through 5. Negative addresses are outside this model.",
        horizontal(
            range(6),
            [
                (
                    f"d = {d}",
                    [
                        warn(f"× {i + d}") if not 0 <= i + d < 6 else ok(i + d)
                        for i in range(6)
                    ],
                )
                for d in [1, -2]
            ],
            "Visit",
        )
        + note(
            "× The column names the invalid visit. Its entry gives the bad address."
        ),
        "The positive shift loses A[5]. Shifting by −2 instead loses A[0] and A[1]. For −2 and −1 Python lists would silently index from the end. Index 6 would raise an error.",
        "For d = 2, which visits must be skipped?",
        ("Only 5", "4 and 5", "0 and 1"),
        "4 and 5",
        "They request X[6] and X[7].",
    )


def example_tags():
    return study(
        "How can two loads become one pair?",
        "Two distinct load sites L[0] and L[1] belong to statement S. Both read X[0]. The relation records distinct pairs.",
        col(
            "Assign each load to its statement",
            sequence("L[0]", sel("S")) + sequence("L[1]", sel("S")),
        )
        + pair(
            col(
                "Two distinct load sites",
                sequence("L[0]", "X[0]") + sequence("L[1]", "X[0]"),
                "Two pairs.",
            ),
            col(
                "Replace each site by its owner",
                sequence(hi("S"), "X[0]"),
                "One distinct pair. Both routes have the same endpoints.",
            ),
        ),
        "The mapped relation keeps the statement and target. It loses the number of load sites and their identities.",
        "Add L[2] owned by S and reading X[1]. How many owner-to-target pairs survive?",
        ("One", "Three", "Two"),
        "Two",
        "The first two loads still collapse to S → X[0]. The new target adds S → X[1].",
    )


def example_guards():
    return study(
        "Which decisions still need a flag?",
        "There are six possible samples. Only indices below length 4 run. Each reads a flag that says keep or replace. In this example the flag says keep at even indices.",
        horizontal(
            range(6),
            [
                ("Action", ["K", "R", "K", "R", gap, gap]),
                ("Flag", [hi("✓")] * 4 + [gap, gap]),
            ],
            "Index",
        )
        + legend(
            ("K · Keep", ""),
            ("R · Replace", ""),
            ("✓ Read flag", "hi"),
            ("Inactive", "gap"),
        ),
        "Every active decision needs a flag, including the two replace branches. Only the two inactive samples avoid the decision entirely.",
        "At length 5, suppose only index 0 is kept. How many flags are read?",
        ("One", "Six", "Five"),
        "Five",
        "All five active samples read a flag. One keeps the pixel and four replace it.",
    )


def example_dependences():
    return study(
        "Which write is still visible?",
        "One slot is written at times 0, 2 and 4. Compare three read times for R. In each row, look left to find the newest earlier write.",
        tab(["Tick", *range(6)], [lastwrite(t) for t in (1, 3, 5)], "strip")
        + legend(("R · read", "hi"), ("Supplying write", "sel")),
        "At t = 1, 3 and 5, the sources are W0, W1 and W2 respectively. At t = 4 a tie with W2 requires an ordering rule.",
        "If W1 moves to time 4 and W2 to time 6, what reaches the read at 3?",
        ("W0", "W1", "W2"),
        "W0",
        "W0 is the only earlier write.",
    )


def example_kills():
    return study(
        "What can a read see after an erase?",
        "W puts a value in one cell. K ends its lifetime. The bits may remain, but R cannot use the old value. N writes a fresh value. Read each run from left to right until R asks for the cell.",
        tab(
            ["Tick", 0, 1, 2, 3, "R sees"],
            [
                ["Keep", "W", "·", "R", "·", ok("old")],
                ["Early K", "W", warn("K"), "R", "·", warn("Invalid")],
                ["Late K", "W", "·", "R", "K", ok("old")],
                ["Refill", "W", "K", hi("N"), "R", hi("new")],
            ],
            "kills",
        )
        + note(
            "Read left to right. A dot means no event. In the last run R waits one more tick, so N has time to replace the erased value."
        ),
        "An early erase cuts off older writes, even if the bits remain. Only a later write can supply a new value.",
        "In the order W, N, K, R, which write can R use?",
        ("N", "W", "Neither"),
        "Neither",
        "K erases the newer value too. Neither write survives.",
    )


def example_boundary():
    return study(
        "Which writes survive the region?",
        "The region first reads X[0], then writes A[i] into each X[i]. Then B overwrites the even cells. All four cells are needed at exit. Read down each column.",
        horizontal(
            range(4),
            [
                ("A writes", [warn("A0"), ok("A1"), warn("A2"), ok("A3")]),
                ("B writes", [ok("B0"), gap, ok("B2"), gap]),
                ("At exit", [hi("B0"), hi("A1"), hi("B2"), hi("A3")]),
            ],
            "Cell",
        )
        + legend(
            ("Overwritten", "warn"),
            ("Survives", "ok"),
            ("Last writer", "hi"),
            ("No write", "gap"),
        )
        + col(
            "Zoom in on X[0] · events in order",
            tab(
                ["Event", "Entry", "Read", "A0", "B0", "Exit"],
                [["Value", "input", "input", warn("a"), hi("b"), "b"]],
            ),
            "A0 writes a. B0 writes b. The columns mark events without measuring duration. The read uses the input, and no read sees a before b replaces it.",
        ),
        "A value is live on exit if it still supplies a requested cell there. The entry read and the exit request can depend on different writers.",
        "If B covers odd cells instead, who supplies X[2] at exit?",
        ("B2", "The input", "A2"),
        "A2",
        "B skips cell 2 and leaves the first write intact.",
    )


def example_dense():
    return study(
        "Which entry must the caller supply?",
        "A reader needs all seven entries, X[0] through X[6]. A check marks a definite local write before the read. The caller must supply every required entry that lacks a local writer.",
        horizontal(
            range(7),
            [
                ("Need", ["●"] * 7),
                ("Before", [ok("✓") if i != 3 else warn("×") for i in range(7)]),
                ("After", [ok("✓") if i != 3 else hi("✓") for i in range(7)]),
            ],
            "Index",
        )
        + legend(("× From caller", "warn"), ("✓ Added write", "hi")),
        "Subtract locally written cells from required cells. X[3] must initially come from the caller. After a new write supplies X[3], no input is missing.",
        "Suppose the missing writes are now X[1] and X[5]. Add a write to X[3]. What must the caller still supply?",
        ("No inputs", "Only X[5]", "X[1] and X[5]"),
        "X[1] and X[5]",
        "The new write targets an already covered cell. Both gaps remain.",
    )
