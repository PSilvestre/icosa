import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import icosa as ic
    import marimo as mo
    import diagrams
    from classroom import Lesson

    page = Lesson(61)
    return diagrams, ic, mo, page


@app.cell
def _(page):
    page.intro(r"""
    Given a row of numbers, answer every question of the form “what is the largest
    value between positions i and j, inclusive?” For the row 3, 1, 8 the answer
    for [0,1] is 3 and the answer for [0,2] is 8.

    ## Reuse the two shorter answers

    Write M[i,i] = X[i]. For a longer interval, drop the left endpoint in one copy
    and the right endpoint in another. Their union is the original interval. Take
    the larger of their two maxima.

    $$M[i,j] = \max(M[i+1,j], M[i,j-1]) \quad (i < j).$$

    A serial loop scans rows from bottom to top and each row from left to right.
    Thus the lower cell and the left cell are ready. Can we run an entire diagonal
    together?

    The original clock uses −i so larger row numbers come first. The
    analysis finds the producer of each operand under that clock. We
    then ask the scheduler to align (i,j) with (i+1,j+1) in the first
    time coordinate. Moving both endpoints by one keeps the interval
    width unchanged. The check still uses the original dependences.
    """)


@app.cell
def _(mo):
    control = mo.ui.slider(3, 7, step=1, value=5, show_value=True, label="Input length")
    mo.as_html(control)
    return (control,)


@app.cell
def _(control, ic, mo):
    values = [3, 1, 8, 2, 5, 7, 9][: control.value]
    n = len(values)
    work = ic.Set("[N] -> { S[i,j] : 0<=i<=j<N }")
    scan = ic.Relation("[N] -> { S[i,j]->[-i,j] : 0<=i<=j<N }")
    access = ic.Accesses(
        reads=ic.Relation(
            "[N] -> { S[i,j]->M[i+1,j] : 0<=i<j<N; S[i,j]->M[i,j-1] : 0<=i<j<N }"
        ),
        must_writes=ic.Relation("[N] -> { S[i,j]->M[i,j] : 0<=i<=j<N }"),
        exit=ic.Set("[N] -> { M[i,j] : 0<=i<=j<N }"),
    )
    facts = access.analyze(work, ic.Times(scan))
    wave = ic.Rule.align("wave", ic.Relation("{ S[i,j]->S[i+1,j+1] }"))
    result = facts.problem([wave]).solve()
    facts.check(result)
    table = {}
    pairs = result.schedule_map.pairs({"N": n})
    for (_, (i, j)), (_, stamp) in sorted(pairs, key=lambda p: p[1][1]):
        assert stamp[0] == j - i
        table[i, j] = values[i] if i == j else max(table[i + 1, j], table[i, j - 1])
        assert table[i, j] == max(values[i : j + 1])
    assert len(table) == n * (n + 1) // 2
    mo.show_code()
    return n, table


@app.cell
def _(diagrams, n, table):
    diagrams.trace(
        "Interval maxima by left endpoint i and right endpoint j",
        range(n),
        [(f"i={i}", [table.get((i, j)) for j in range(n)]) for i in range(n)],
        focus={(i, j) for i, j in table if j - i == 1},
        ticks={(i, j): j - i for i, j in table},
    )


@app.cell
def _(mo):
    mo.md(r"""
    ## Read the table as a proof

    The main diagonal gives the input. Green cells cover two numbers. M[0,2]
    combines M[1,2] = 8 and M[0,1] = 3. Their shared element X[1] counts twice,
    which is harmless because max(x,x) = x.

    Every read crosses from width j − i − 1 to width j − i. Induction on width
    proves that the operands are ready and correct for every N ≥ 1. The schedule
    check covers the symbolic access model. The assertions also test the
    arithmetic for the displayed input.

    There are N(N+1)/2 entries and N successive waves. Computing every maximum
    from scratch would scan a total of N(N+1)(N+2)/6 elements. We still store the
    entire table because every interval is an output.
    """)


@app.cell
def _(page):
    page.read(r"""
    Review the [original access order](05_accesses.py) and
    [wavefronts](15_waves.py).
    """)


@app.cell
def _(mo):
    answer = mo.ui.radio(
        ["Yes", "No"], label="Would addition work with the same recurrence?"
    )
    expected = "No"
    mo.as_html(answer)
    return answer, expected


@app.cell
def _(answer, expected, page):
    page.feedback(
        answer.value,
        expected,
        "For three numbers the middle value would be added twice.",
        "Look at the intersection of the shorter intervals.",
    )


if __name__ == "__main__":
    app.run()
