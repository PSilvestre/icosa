import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import icosa as ic
    import marimo as mo
    from classroom import Lesson
    from diagrams import trace

    page = Lesson(32)
    return ic, mo, page, trace


@app.cell
def _(page):
    page.intro(r"""
    A ring has N updates. Each positive index must precede its neighbour
    one step to the left. When N reaches three, a boundary rule also puts
    the first update before the last. Is this a contradiction at every size?

    ## Ask for a witness

    A parameter is fixed during one execution. A **binding** supplies its
    value. Leave the parameter free to ask whether *some* size fails.
    Then bind it to a particular size. The shaded cells mark edges on a
    cycle returned by Icosa. Rows are sources and columns are destinations.

    Setting the selector to zero leaves N free. The allowed sizes start at one.
    """)


@app.cell
def _(mo):
    control = mo.ui.slider(
        0, 5, step=1, value=0, show_value=True, label="N (0 searches all sizes)"
    )
    mo.as_html(control)
    return (control,)


@app.cell
def _(control, ic, mo, trace):
    _p = ic.Problem.parse("""
    domain=[N]->{U[i]:0<=i<N}
    prev=[N]->{U[i]->U[i-1]}
    wrap=[N]->{U[0]->U[N-1]:N>=3}
    """)
    _query = _p.analyze_cycle({"N": control.value} if control.value else None)
    result = _query.kind
    assert result == ("acyclic" if control.value in (1, 2) else "cycle")
    _n = _query.parameters["N"] if result == "cycle" else control.value
    _edges = {(e.before[1][0], e.after[1][0]): e.rule for e in _query.witnesses}
    if result == "cycle":
        _small = _query.problem()
        assert _small.diagnose_cycle() is not None
        _why = f"The witness fixes N = {_n}. The reduced problem keeps just the cycle edges, with no free parameters."
    else:
        _why = "The closing rule is absent. A decreasing clock orders all remaining edges at this size."
    mo.vstack(
        [
            trace(
                f"Cycle edges only · N = {_n}",
                range(_n),
                [
                    (f"U[{i}]", [_edges.get((i, j)) for j in range(_n)])
                    for i in range(_n)
                ],
                errors=set(_edges),
            ),
            mo.md(f"""
    **{result}** · {_why}

    `problem.analyze_cycle()` can find one bad binding. Its
    `problem()` method on a cycle result gives a concrete reproducer.
    Here we can also prove the threshold. For N below three the guard
    is false. At every larger size the chain returns to its starting point.

    A blank matrix shows no cycle edges. The ordinary chain may still
    contain dependencies. An inconclusive query would leave the question open.
    """),
        ]
    )
    return (result,)


@app.cell
def _(page):
    page.read(r"""
    After fixing the parameter, [save and replay the problem](31_search.py).
    The reduced case should still fail even if the optimizer makes different
    choices.
    """)


@app.cell
def _(mo, result):
    answer = mo.ui.radio(["Yes", "No"], label="Does the current query exhibit a cycle?")
    expected = "Yes" if result == "cycle" else "No"
    mo.as_html(answer)
    return answer, expected


@app.cell
def _(answer, expected, page):
    page.feedback(
        answer.value,
        expected,
        "A binding with a closed walk disproves a universal claim of safety.",
        "Check whether the closing edge is active.",
    )


if __name__ == "__main__":
    app.run()
