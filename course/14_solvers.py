import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import figures as f
    import icosa as ic
    import marimo as mo
    from classroom import Lesson

    page = Lesson(14)
    return f, ic, mo, page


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
def _(f, solutions, solver):
    _panels = []
    for _name, (_, _times) in solutions.items():
        _rows = ""
        for _i in range(3):
            _cells = f.th(_i)
            for _j in range(3):
                _t = _times[_i, _j][0]
                _cells += f.td(_t, "done focus" if _t == _times[0, 0][0] else "")
            _rows += f.row(_cells)
        _a = _times[1, 0][0] - _times[0, 0][0]
        _b = _times[0, 1][0] - _times[0, 0][0]
        _panels.append(
            f.panel(
                _name.title() + (" · selected" if _name == solver else ""),
                f.table(_name + " first coordinate", ["i ↓", 0, 1, 2], _rows),
                f"Down +{_a} · Right +{_b}",
            )
        )
    f.study(
        "Where does the first coordinate tie?",
        f.pair(*_panels),
        "Column j runs across each grid. Boxes mark cells that share their "
        "first time coordinate with A[0,0]. Compare the full times to resolve a tie.",
    )


@app.cell
def _(ic):
    _problem = ic.Problem.parse(
        "domain={A[i,j] : 0<=i<3 and 0<=j<3}\n"
        "right={A[i,j]->A[i,j+1]}\n"
        "down={A[i,j]->A[i+1,j]}"
    )
    solutions = {}
    for _name in ("pluto", "feautrier"):
        _result = _problem.solve(_name)
        _problem.check(_result)
        _times = {tuple(p): t for (_, p), (_, t) in _result.map().pairs()}
        assert len(_times) == 9
        for _i in range(3):
            for _j in range(3):
                if _i > 0:
                    assert _times[_i - 1, _j] < _times[_i, _j]
                if _j > 0:
                    assert _times[_i, _j - 1] < _times[_i, _j]
        solutions[_name] = _result, _times
    return (solutions,)


@app.cell
def _(control, solutions):
    solver = "feautrier" if control.value else "pluto"
    result, times = solutions[solver]
    return result, solver, times


@app.cell
def _(mo, solver, times):
    _a = times[1, 0][0] - times[0, 0][0]
    _b = times[0, 1][0] - times[0, 0][0]
    assert min(_a, _b) >= 0
    mo.md(f"""
    {solver.title()} chose **a = {_a}** and **b = {_b}**.
    They give a delay of {_a} downwards and {_b} to the right.

    Both solvers build *affine* time coordinates such as `2*i + j + 1`.
    Pluto groups coordinates into bands that keep dependence distances
    nonnegative within the band. Feautrier favours resolving more dependences
    early. A coordinate *carries* an edge when it first separates its endpoints.

    From `problem.solve("{solver}").map()`, compare these three timestamps.

    | Origin A[0,0] | Right A[0,1] | Down A[1,0] |
    |---|---|---|
    | `{times[0, 0]}` | `{times[0, 1]}` | `{times[1, 0]}` |

    The notebook’s full graph uses the whole tuple to settle ties. Try both solvers.
    """)


@app.cell
def _(f, result):
    f.inspect_plot(result.plot())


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
def _(mo, solver, times):
    _start = times[0, 0][0]
    _right = times[0, 1][0] > _start
    _down = times[1, 0][0] > _start
    answer = mo.ui.radio(
        ["Neither", "Right only", "Down only", "Both"],
        label=f"Which edges from A[0,0] does {solver.title()} carry in the first coordinate?",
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
