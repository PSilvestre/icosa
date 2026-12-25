import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import figures as f
    import icosa as ic
    import marimo as mo
    from classroom import Lesson

    page = Lesson(22)
    return f, ic, mo, page


@app.cell
def _(page):
    page.intro(
        """
    Three updates must run backwards, `U[2] → U[1] → U[0]`.
    A clock that runs forward fails. Does that mean the rules are
    impossible? Try adding one more edge and compare the evidence.
    """,
    )


@app.cell
def _(mo):
    mo.md(r"""
    ## Ask which claim failed

    Consider the three times assigned by the forward clock t(i) = i.
    For the edge from 2 to 1 the time difference is 1 − 2 = −1. Adding
    the same constant to every time cannot change that difference.
    Reversing the slope changes it to +1.

    Compare the two candidate clocks. The entries are the target time
    minus the source time. A cross means that the proposed order violates
    the corresponding rule. Add the closing edge and follow the chain.
    """)


@app.cell
def _(mo):
    control = mo.ui.checkbox(value=False, label="Also require U[0] before U[2]")
    mo.as_html(control)
    return (control,)


@app.cell
def _(control):
    from diagrams import trace as _trace

    _edges = [(2, 1), (1, 0)] + ([(0, 2)] if control.value else [])
    _slopes = [1, -1]
    _trace(
        "Delay on each required edge",
        [f"{i} → {j}" for i, j in _edges],
        [
            (
                name,
                [
                    f"{k * (j - i):+} " + ("×" if k * (j - i) < 0 else "")
                    for i, j in _edges
                ],
            )
            for name, k in zip(["Forward", "Backward"], _slopes, strict=True)
        ],
        errors={
            (r, c)
            for r, k in enumerate(_slopes)
            for c, (i, j) in enumerate(_edges)
            if k * (j - i) < 0
        },
    )


@app.cell
def _(control, ic, mo):
    _prev = ic.Relation("{ U[i]->U[i-1]:1<=i<3 }")
    _partial = ic.Relation("{ U[2]->U[1] }")
    assert _prev - _partial == ic.Relation("{ U[1]->U[0] }")
    _rules = [ic.Rule.before("prev", _prev)]
    if control.value:
        _rules.append(ic.Rule.before("wrap", ic.Relation("{ U[0]->U[2] }")))
    problem = ic.Problem(ic.Set("{ U[i]:0<=i<3 }"), _rules)
    _limited = problem.analyze_cycle(budget=0)
    assert _limited.kind == "inconclusive"
    mo.md(f"""
    An order containing only `U[2] → U[1]` leaves `U[1] → U[0]`
    **missing**. This tells us about that proposed order. To decide whether
    *any* order works, inspect the rules independently.

    ```python
    problem.analyze_cycle(budget=0).kind
    problem.diagnose_cycle()
    ```

    The first query returns **{_limited.kind}**. Its work budget ran out.
    The second checks this finite input for a concrete cycle.
    """)
    return (problem,)


@app.cell
def _(control, f, ic, problem):
    conflict = problem.diagnose_cycle()
    assert (conflict is not None) == control.value
    if conflict is None:
        conflict = problem.diagnose_family()
        assert conflict is not None and conflict.kind == "exhausted"
        _schedule = problem.solve(ic.Solver.shared(coefficients=[[-1]]))
        problem.check(_schedule)
    else:
        _edges = conflict.witnesses
        assert len(_edges) == 3
        assert all(edge.before == _edges[i - 1].after for i, edge in enumerate(_edges))
    f.inspect_plot(conflict.plot())
    return (conflict,)


@app.cell
def _(conflict, mo):
    if conflict.kind == "cycle":
        _edges = conflict.witnesses
        _path = [_edges[0].before, *(edge.after for edge in _edges)]
        _walk = " → ".join(f"U[{i}]" for _, [i] in _path)
        _message = f"""
        **A concrete cycle rules out every strict order.** Follow
        `{_walk}` back to the starting update. Each step must increase
        time, which would place that update before itself.
        """
    else:
        _message = """
        **The default shared clock family is exhausted.** The witness
        defeats clocks of the form `i + offset`. A constant offset cannot
        change the direction. Trying slope −1 with
        `ic.Solver.shared(coefficients=[[-1]])` gives a checked schedule.
        """
    mo.md(_message)


@app.cell
def _(mo):
    mo.md(r"""
    ## What the evidence justifies

    A missing pair refutes the proposed order. Exhausting a family rules
    out the choices in that family. An exhausted **budget** leaves an
    open question. A concrete cycle goes further. Adding up the time
    differences around a closed path gives zero because every time appears
    once with each sign. Strict order would make every difference positive,
    so no strict schedule could satisfy that path.
    """)


@app.cell
def _(page):
    page.read(r"""
    A missing arrow is enough to reject [one proposed
    timestamp](08_schedules.py). To find out how far a solver got before
    stopping, [inspect its search](31_search.py).
    """)


@app.cell
def _(conflict, mo):
    expected = "No" if conflict.kind == "cycle" else "Yes"
    answer = mo.ui.radio(
        ["Yes", "No", "The evidence is inconclusive"],
        label="Can a change of slope alone give a legal clock for these rules?",
    )
    mo.as_html(answer)
    return answer, expected


@app.cell
def _(answer, expected, page):
    page.feedback(
        answer.value,
        expected,
        "A different slope can reverse a chain. A cycle requires fixing a contradictory rule.",
        "Check whether the arrows close a loop or only reject the tested slope.",
    )


if __name__ == "__main__":
    app.run()
