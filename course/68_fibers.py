import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import figures as f
    import icosa as ic
    import marimo as mo
    from classroom import Lesson

    page = Lesson(68)
    return f, ic, mo, page


@app.cell
def _(page):
    page.intro(r"""
    A camera reads every fourth column. Odd rows shift the pattern by two. Moving
    the entire sensor one column to the right shifts every row again. What stride
    should a compiler use to scan a single row?

    ## Decide which coordinates stay fixed

    The **fiber** over a row contains all the columns paired with that row. With
    offset N and row i, the valid columns obey

    $$x \equiv N + 2i \pmod{4}.$$

    Across all offsets any x is possible. At fixed N the two row patterns together
    have spacing two. At fixed N and i each row has spacing four. Move N and check
    which dots shift together.
    """)


@app.cell
def _(mo):
    control = mo.ui.slider(
        0, 3, step=1, value=1, show_value=True, label="Sensor offset N"
    )
    mo.as_html(control)
    return (control,)


@app.cell
def _(control, ic, mo):
    n = control.value
    grid = ic.Set("[N]->{P[i,x]:0<=i<4 and (x-N-2i)%4=0}")
    all_x = grid.stride(1)[0][1]
    fixed = grid.bind(N=n)
    one_frame = fixed.stride(1)[0][1]
    support, numerator, denominator, step = grid.fiber_stride(1, [0])[0][1]
    window = fixed & ic.Set("{P[i,x]:0<=x<10}")
    assert all_x[1] == 1 and one_frame[1] == 2 and step == 4
    assert support.bind(N=n).count() == 4
    for i in range(4):
        values = {"param": [n], "input": [i]}
        base, terms = numerator
        offset = base + sum(values[kind][col] * a for kind, col, a in terms)
        assert (offset - denominator * (n + 2 * i)) % (denominator * step) == 0
    mo.show_code()
    return n, window, step


@app.cell
def _(f, n, step, window):
    _points = {tuple(p) for _, p in window.points()}
    _rows = []
    for _i in range(4):
        _cells = "".join(
            f.td("●", "done") if (_i, x) in _points else f.td("", "idle")
            for x in range(10)
        )
        _rows.append(f.row(f.th(_i) + _cells))
    f.study(
        "Which columns x does each row read?",
        f.table("Sensor reads", ["i ↓", *range(10)], "".join(_rows), "photo"),
        "Rows i increase downward and columns x run to the right, "
        "as in the next chapter’s triangle.",
        f"Row 0 starts at {n} and row 1 starts at {(n + 2) % 4}. "
        f"Both advance by {step} columns.",
    )


@app.cell
def _(mo):
    mo.md(r"""
    ## Recover a loop bound from a congruence

    At N = 1, row 1 has offset 3. From a lower bound of 4 the first legal column
    is 7. In general advance from L by the nonnegative remainder of offset − L
    modulo the step. The upper bound still needs its own test.

    `fiber_stride` returns a support set and an offset written as a linear
    numerator divided by a denominator. The offset only matters modulo the step.
    Here N + 2i and N − 2i differ by a multiple of four. A step of zero describes
    a fixed value.

    A stride describes a containing progression. A guard may still punch holes in
    it, or one row might admit only a narrower progression. Inspect the remaining
    tests before generating the scan.
    """)


@app.cell
def _(page):
    page.read(r"""
    Derive [the remainder rule](45_division.py) and look inside [a generated
    scan](76_scans.py).
    """)


@app.cell
def _(mo):
    answer = mo.ui.radio(
        ["1, 5, 9", "3, 7", "0, 4, 8"],
        label="At N = 1, which columns appear on row 2 in the window?",
    )
    expected = "1, 5, 9"
    mo.as_html(answer)
    return answer, expected


@app.cell
def _(answer, expected, page):
    page.feedback(
        answer.value,
        expected,
        "The offset is 5, congruent to 1 modulo 4.",
        "Reduce 1 + 2×2 modulo four.",
    )


if __name__ == "__main__":
    app.run()
