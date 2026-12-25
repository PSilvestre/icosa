import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import figures as f
    import icosa as ic
    import marimo as mo
    from classroom import Lesson

    page = Lesson(52)
    return f, ic, mo, page


@app.cell
def _(page):
    page.intro(r"""
    An image filter processes even positions only. At position i it pays i + 1
    units of work. Does doubling the row length double the work?

    ## Count first, then sum

    For 0 ≤ i < N, write i = 2k. At N = 2m we get m choices. At N = 2m + 1 we get
    m + 1. A **quasi-polynomial** uses a polynomial on each residue class. Here
    the two formulas are N/2 and (N+1)/2. The count equals the ceiling of N/2.

    Look at the columns where the count changes. Predict the extra work of
    admitting the next even position, including the first position of an empty
    row.
    """)


@app.cell
def _(mo):
    control = mo.ui.slider(0, 8, step=1, value=5, show_value=True, label="Length N")
    mo.as_html(control)
    return (control,)


@app.cell
def _(control, ic, mo):
    n = control.value
    pixels = ic.Set("[N]->{X[i]:0<=i<N and i%2=0}")
    count = pixels.cardinality()
    cost = pixels.weighted(ic.Relation("{X[i]->[i+1]}"))
    moment = pixels.moment([0])
    assert count(N=n) == (n + 1) // 2
    assert cost(N=n) == moment(N=n) + count(N=n)
    assert cost(N=n) == count(N=n) ** 2
    mo.show_code()
    return cost, count, n


@app.cell
def _(cost, count, f, n):
    _ns = range(9)
    _costs = [cost(N=i) for i in _ns]
    _added = ["–"] + [_costs[i] - _costs[i - 1] for i in range(1, 9)]
    _rows = ""
    for _label, _values in (
        ("Visits", [count(N=i) for i in _ns]),
        ("Cost", _costs),
        ("Added", _added),
    ):
        _cells = "".join(
            f.td(v, "now" if i == n else "") for i, v in enumerate(_values)
        )
        _rows += f.row(f.th(_label) + _cells)
    f.study(
        "How much work does the next position add?",
        f.table("Visits and work by length", ["N", *_ns], _rows, "pipeline"),
        "Added compares each length with the previous one. There is no previous length "
        "at 0. Length 7 adds seven units, and length 8 adds none.",
    )


@app.cell
def _(mo):
    mo.md(r"""
    ## Why a quadratic appears

    For c visits we pay 1, 3, 5, up to 2c − 1. Pair the list with its reverse.
    Every pair sums to 2c, and there are c pairs. Dividing by two gives $c^2$. The
    first moment sums the indices alone. Adding the visit count restores the unit
    charge per visit.

    All coefficients in the original loop test were constant. Counting and summing
    can still give higher-degree results. For example, the graph of $N^2$ on all
    nonnegative integers cannot be described by a Presburger formula. A
    single-valued Presburger graph on that line is eventually affine on each of
    finitely many residue classes. The successive differences of the square grow
    without bound even along one fixed progression.

    A count formula is an answer to a query. It does not automatically become a
    legal affine loop bound.
    """)


@app.cell
def _(page):
    page.read(r"""
    Compare the [triangle count](04_counting.py) with the cost of [independent
    tiles](30_recomputation.py).
    Use [a count as a guarded cost](69_guarded.py).
    """)


@app.cell
def _(mo):
    answer = mo.ui.radio(
        ["Zero", "Five", "Six"],
        label="When N grows from 5 to 6, how much work is added?",
    )
    expected = "Zero"
    mo.as_html(answer)
    return answer, expected


@app.cell
def _(answer, expected, page):
    page.feedback(
        answer.value,
        expected,
        "The new position is 5, which is odd.",
        "The upper endpoint is excluded.",
    )


if __name__ == "__main__":
    app.run()
