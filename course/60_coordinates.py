import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import diagrams
    import icosa as ic
    import marimo as mo
    from classroom import Lesson

    page = Lesson(60)
    return diagrams, ic, mo, page


@app.cell
def _(page):
    page.intro(r"""
    Each cell of a grid needs the values above it and to its left, wherever those
    neighbours exist. On paper, give cell (i,j) the time i + j. Which cells can
    start together?

    ## First separate the edges you can

    Try the more general first coordinate $t = ai + j$. A step right increases t
    by 1. A step down increases t by a. An edge with positive change is already
    ordered. A zero leaves a tie. A negative change reverses the edge.

    Give each cell the pair $[t,i]$. Compare first coordinates first. Only if they
    agree do we compare the second coordinates. Set a to zero and follow the first
    column down. Then try −1.
    """)


@app.cell
def _(mo):
    control = mo.ui.slider(
        -1, 2, step=1, value=0, show_value=True, label="Coefficient a"
    )
    mo.as_html(control)
    return (control,)


@app.cell
def _(control, ic, mo):
    a = control.value
    grid = ic.Set("{ A[i,j] : 0<=i<3 and 0<=j<4 }")
    steps = ic.Relation("{ A[i,j]->A[i+1,j]; A[i,j]->A[i,j+1] }")
    edges = steps.restrict(grid, grid)
    clock = ic.Relation(f"{{A[i,j]->[{a}*i+j,i]}}").restrict(grid)
    bad = edges - clock.lex_less_than(clock)
    assert bad.is_empty() == (a >= 0)
    if bad.is_empty():
        ic.Problem(grid, edges).check(clock)
    mo.show_code()
    return a, bad, clock


@app.cell
def _(a, bad, clock, diagrams):
    _stamps = {tuple(p): f"{t},{i}" for (_, p), (_, [t, i]) in clock.pairs()}
    _wrong = {tuple(p) for _, (_, p) in bad.pairs()}
    _key = "Each cell shows t,i. Green marks t = 1."
    if _wrong:
        _key += " Red takes priority at targets of reversed edges."
    diagrams.trace(
        _key,
        range(4),
        [(f"i={i}", [_stamps[i, j] for j in range(4)]) for i in range(3)],
        focus={(i, j) for i in range(3) for j in range(4) if a * i + j == 1},
        errors=_wrong,
    )


@app.cell
def _(mo):
    mo.md(r"""
    ## Which constraints survive?

    At a = 0 every column ties. The second coordinate i grows by one on each remaining
    edge. It makes the whole order legal, but we cannot run a column in parallel.

    At a = 1 every edge advances the first coordinate. Cells at the same t form a
    **wavefront**. They need no order among themselves. The second coordinate just
    gives a serial traversal. At a = −1 no second coordinate can repair the
    reversal.

    For an affine clock a scheduler can require nonnegative change on a whole
    dependence polyhedron using Farkas multipliers. It may then restrict the next
    search to the edges with zero change. Legality permits both a = 1 and a = 2. A
    preference for short producer-to-consumer distances favours 1 here.
    """)


@app.cell
def _(page):
    page.read(r"""
    Connect the [certificate for a single row](13_farkas.py) to [parallel
    waves](15_waves.py).
    """)


@app.cell
def _(mo):
    answer = mo.ui.radio(
        ["Right", "Down", "Both"],
        label="At a = 0, which edges still tie after the first coordinate?",
    )
    expected = "Down"
    mo.as_html(answer)
    return answer, expected


@app.cell
def _(answer, expected, page):
    page.feedback(
        answer.value, expected, "Moving down leaves j fixed.", "Substitute zero into t."
    )


if __name__ == "__main__":
    app.run()
