import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import icosa as ic
    import marimo as mo
    from classroom import Lesson

    page = Lesson(14)
    return ic, mo, page


@app.cell
def _(page):
    page.intro(
        """
    Return to a 3 × 3 grid. Every cell sends its value right and down where possible.
    A compiler can search for timestamps using just those two rules.
    Can the first coordinate alone put every producer before its consumers?
    """,
    )


@app.cell
def _(mo):
    mo.md(r"""
    ## Turn dependencies into constraints on time

    Use a candidate first coordinate `t(i,j) = a*i + b*j` for the whole grid.
    A step down increases time by a. A step right increases it by b. The
    nonnegative-delay conditions from Farkas reduce to `a ≥ 0` and `b ≥ 0`.
    Strictly positive coefficients order both sets of edges immediately.

    For example, (1,0) leaves each row tied. The pair (1,1) separates
    all neighbours, even though diagonal cells still tie. Compare those
    possibilities with the first coordinate that each solver actually chose.
    """)


@app.cell
def _(mo):
    control = mo.ui.checkbox(value=False, label="Use Feautrier instead of Pluto")
    mo.as_html(control)
    return (control,)


@app.cell
def _(times):
    from diagrams import trace as _trace

    _t = {p: ts[0] for p, ts in times.items()}
    _trace(
        "First coordinate of the checked schedule",
        range(3),
        [(f"Row {i}", [_t[i, j] for j in range(3)]) for i in range(3)],
        focus={p for p, t in _t.items() if t == _t[0, 0]},
    )


@app.cell
def _(control, ic):
    solver = "feautrier" if control.value else "pluto"
    _problem = ic.Problem.parse(
        "domain={A[i,j] : 0<=i<3 and 0<=j<3}\n"
        "right={A[i,j]->A[i,j+1]}\n"
        "down={A[i,j]->A[i+1,j]}"
    )
    result = _problem.solve(solver)
    _problem.check(result)
    times = {tuple(p): t for (_, p), (_, t) in result.schedule_map.pairs()}
    assert len(times) == 9
    for _i in range(3):
        for _j in range(3):
            if _i > 0:
                assert times[_i - 1, _j] < times[_i, _j]
            if _j > 0:
                assert times[_i, _j - 1] < times[_i, _j]
    return result, solver, times


@app.cell
def _(mo, solver, times):
    _a = times[1, 0][0] - times[0, 0][0]
    _b = times[0, 1][0] - times[0, 0][0]
    assert min(_a, _b) >= 0
    mo.md(f"""
    The chosen coefficients are **a = {_a}** and **b = {_b}**.
    They give a delay of {_a} downwards and {_b} to the right.

    Both solvers build *affine* time coordinates such as `2*i + j + 1`.
    Pluto groups coordinates into bands that keep dependence distances
    nonnegative within the band. Feautrier favours resolving more dependences
    early. A coordinate *carries* an edge when it first separates its endpoints.

    From `problem.solve("{solver}").schedule_map`, compare these three timestamps.

    | Origin A[0,0] | Right A[0,1] | Down A[1,0] |
    |---|---|---|
    | `{times[0, 0]}` | `{times[0, 1]}` | `{times[1, 0]}` |

    The trace below uses the whole tuple to settle ties. Try both solvers.
    """)


@app.cell
def _(result):
    result.plot().interactive()


@app.cell
def _(mo):
    mo.md(r"""
    ## Recover the solver's coefficients

    Subtract the entry at the origin from the entry immediately below it
    to recover a. Subtract the origin from the entry to its right to recover b.
    The offset cancels. Green cells share the first coordinate with the origin.

    A **band** groups adjacent time coordinates whose order constraints
    allow the compiler to transform the loops together. Pluto seeks useful
    bands. Feautrier tries to separate many required pairs early. Both
    still owe the same proof. The full timestamp must strictly increase
    along every required edge, whichever objective wins.
    """)


@app.cell
def _(page):
    page.read(r"""
    Compare the rows with the [certificate for a triangular
    domain](13_farkas.py). Which required pairs still need a later row after
    the first one?
    """)


@app.cell
def _(mo, times):
    _start = times[0, 0][0]
    _right = times[0, 1][0] > _start
    _down = times[1, 0][0] > _start
    answer = mo.ui.radio(
        ["Neither", "Right only", "Down only", "Both"],
        label="Which edges from A[0,0] does the first time coordinate carry?",
    )
    if _right:
        expected = "Both" if _down else "Right only"
    else:
        expected = "Down only" if _down else "Neither"
    mo.as_html(answer)
    return answer, expected


@app.cell
def _(answer, expected, page):
    page.feedback(
        answer.value,
        expected,
        "A tie in the first coordinate leaves the edge for a later coordinate to carry.",
        "Compare only the first number of each neighbour with the first number at the origin.",
    )


if __name__ == "__main__":
    app.run()
