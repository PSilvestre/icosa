import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import figures
    import icosa as ic
    import marimo as mo
    import schedules
    from classroom import Lesson

    page = Lesson(9)
    names = ("Row order", "Reverse columns", "Interchange", "Skew + interchange")
    formulas = ("i,j", "i,-j", "j,i", "i+j,i")
    return figures, formulas, ic, mo, names, page, schedules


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
    the second entries only on a tie. Each grid shows the visit numbers
    after sorting all nine timestamps. The arrows point from a writer to
    a reader. Follow the arrow from P at (0,1) to C at (1,0).
    """)


@app.cell
def _(mo, names):
    control = mo.ui.slider(0, 3, step=1, value=2, show_value=True, label="Traversal")
    _key = " / ".join(f"{i} · {name}" for i, name in enumerate(names))
    mo.vstack([mo.md(_key), control])
    return (control,)


@app.cell
def _(control, edges, formulas, names, schedules, times):
    schedules.orders(control.value, names, formulas, times, edges)


@app.cell
def _(formulas, ic):
    _grid = ic.Set("{ A[i,j] : 0 <= i < 3 and 0 <= j < 3 }")
    edges = ic.Relation("{ A[i,j] -> A[i+1,j-1] }").restrict(_grid, _grid)
    traversals = []
    times = []
    for _k, _formula in enumerate(formulas):
        _clock = ic.Relation(f"{{ A[i,j] -> [{_formula}] }}").restrict(_grid)
        _backward = edges - _clock.lex_less_than(_clock)
        _times = {tuple(p): t for (_, p), (_, t) in _clock.pairs()}
        _delta = [b - a for a, b in zip(_times[0, 1], _times[1, 0], strict=True)]
        assert _delta == ([1, -1], [1, 1], [-1, 1], [0, 1])[_k]
        assert len(_backward.pairs()) == (4 if _delta < [0, 0] else 0)
        if _backward.is_empty():
            ic.Problem(_grid, edges).check(_clock)
        traversals.append((_clock, _delta, _formula))
        times.append(_times)
    return edges, times, traversals


@app.cell
def _(control, traversals):
    clock, delta, formula = traversals[control.value]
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
def _(clock, figures):
    figures.inspect_plot(clock.plot())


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
def _(control, delta, mo, names):
    answer = mo.ui.radio(
        ["First coordinate", "Second coordinate", "Neither, this order is illegal"],
        label=f"In {names[control.value]}, which coordinate first puts P before C?",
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
