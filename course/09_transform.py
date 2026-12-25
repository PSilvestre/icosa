import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import icosa as ic
    import marimo as mo
    from classroom import Lesson

    page = Lesson(9)
    return ic, mo, page


@app.cell
def _(page):
    page.intro(
        """
    On a 3 × 3 grid each cell reads its upper-right neighbour when present.
    Every dependence steps from `A[i,j]` to `A[i+1,j-1]`.
    Can you make the column loop outermost and still respect those arrows?
    """,
    )


@app.cell
def _(mo):
    mo.md(r"""
    ## Follow one value across the grid

    Think of the update `A[i,j] += A[i-1,j+1]` wherever the neighbour
    exists. The value at (0,1) must reach (1,0) before that update runs.
    An outer loop over increasing columns would visit column 0 first.

    The **timestamp** is a pair. Compare its first entries, then compare
    the second entries only on a tie. The grid below gives the visit number
    after sorting the nine timestamps. In the notebook, press Play.
    Compare the two cells above under each traversal.
    """)


@app.cell
def _(mo):
    control = mo.ui.slider(0, 3, step=1, value=0, show_value=True, label="Traversal")
    _key = "0 · Row order / 1 · Reverse columns / 2 · Interchange / 3 · Skew then interchange"
    mo.vstack([mo.md(_key), control])
    return (control,)


@app.cell
def _(clock):
    from diagrams import trace as _trace

    _order = sorted(clock.pairs(), key=lambda pair: pair[1][1])
    _rank = {tuple(p): k for k, ((_, p), _) in enumerate(_order)}
    _trace(
        "Visit number by row and column",
        range(3),
        [(f"Row {i}", [_rank[i, j] for j in range(3)]) for i in range(3)],
        ticks=_rank,
    )


@app.cell
def _(control, ic):
    _grid = ic.Set("{ A[i,j] : 0 <= i < 3 and 0 <= j < 3 }")
    _edges = ic.Relation("{ A[i,j] -> A[i+1,j-1] }").restrict(_grid, _grid)
    formula = ("i,j", "i,-j", "j,i", "i+j,i")[control.value]
    clock = ic.Relation(f"{{ A[i,j] -> [{formula}] }}").restrict(_grid)
    _backward = _edges - clock.lex_less_than(clock)
    _times = {tuple(p): t for (_, p), (_, t) in clock.pairs()}
    _source = _times[0, 1]
    _target = _times[1, 0]
    delta = [b - a for a, b in zip(_source, _target, strict=True)]
    assert delta == ([1, -1], [1, 1], [-1, 1], [0, 1])[control.value]
    assert len(_backward.pairs()) == (4 if delta < [0, 0] else 0)
    if _backward.is_empty():
        ic.Problem(_grid, _edges).check(clock)
    return clock, delta, formula


@app.cell
def _(delta, formula, mo):
    mo.md(f"""
    ```python
    clock = ic.Relation("{{ A[i,j] -> [{formula}] }}").restrict(grid)
    ```

    The clock `[{formula}]` gives every dependence the same time difference
    **`{delta}`**, target minus source. Its first nonzero entry must be positive.

    Reversal negates one coordinate. Interchange swaps the two loops.
    Skew replaces the column by `i+j` before the swap, so points on a diagonal
    tie in the first coordinate. Trace one point to its new timestamp.
    """)


@app.cell
def _(clock):
    clock.plot().interactive()


@app.cell
def _(mo):
    mo.md(r"""
    ## Derive the skew

    Give the outer loop the coordinate `k*i + j` and break ties with `i`.
    Along an edge, the row increases by one and the column decreases by one.
    The outer coordinate therefore changes by `k − 1`. At zero we get
    interchange and go backwards. At one the outer difference vanishes and
    the inner row increases. That is the smallest integer skew that works.

    Reversing the traversal of one axis is a deliberate transformation.
    Reversing a required dependence is a correctness failure. The row-first
    traversal can reverse columns safely because the row already decides
    each edge.
    """)


@app.cell
def _(page):
    page.read(r"""
    The skew adds coordinates to make a diagonal safe. To derive the allowed
    coefficients from the bounds, use [Farkas’ lemma](13_farkas.py).
    """)


@app.cell
def _(delta, mo):
    answer = mo.ui.radio(
        ["First coordinate", "Second coordinate", "Neither, this order is illegal"],
        label="Which coordinate first puts the producer before its consumer?",
    )
    expected = "Neither, this order is illegal"
    if delta[0] > 0:
        expected = "First coordinate"
    elif delta[0] == 0:
        expected = "Second coordinate"
    mo.as_html(answer)
    return answer, expected


@app.cell
def _(answer, expected, page):
    page.feedback(
        answer.value,
        expected,
        "Only [j,i] fails. The skewed clock [i+j,i] breaks each diagonal tie with i.",
        "Compare the times of A[0,1] and A[1,0]. Stop at the first difference.",
    )


if __name__ == "__main__":
    app.run()
