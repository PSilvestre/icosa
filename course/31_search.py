import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import icosa as ic
    import marimo as mo
    from classroom import Lesson
    from diagrams import trace

    page = Lesson(31)
    return ic, mo, page, trace


@app.cell
def _(page):
    page.intro(r"""
    A suffix sum runs from right to left. We need U[3] before U[2], then
    U[1], then U[0]. A compiler reports that it found no schedule.
    How much can we learn by repeating the search?

    ## Keep the evidence with the question

    A **case** records the domain, named rules, solver and work limits.
    An **attempt** is one strategy tried during that search. Work measures
    internal operations, not seconds. Each row of the table below records a
    strategy, the number of clock rows it chose and the work it spent.

    1. Try only forward clocks with a constant offset.
    2. Let Pluto choose slopes, including negative ones.
    3. Add a closing edge from 0 to 3 and try Pluto again.
    4. Remove that edge and give Pluto zero work.

    Predict which trials justify a claim about *every* possible clock.
    """)


@app.cell
def _(mo):
    control = mo.ui.slider(1, 4, step=1, value=1, show_value=True, label="Trial")
    mo.as_html(control)
    return (control,)


@app.cell
def _(control, ic, mo, trace):
    from models import replay as _replay

    _trial = control.value
    _rules = "domain={U[i]:0<=i<4}\nprev={U[i]->U[i-1]}"
    if _trial == 3:
        _rules += "\nwrap={U[0]->U[3]}"
    _p = ic.Problem.parse(_rules)
    _case = ic.Case(
        _p, "shared" if _trial == 1 else "pluto", limit=0 if _trial == 4 else 10000
    )
    _saved = ic.Case.from_json(_case.to_json())
    _report = _replay(_saved)
    result = _report["outcome"]
    assert result == ["exhausted", "checked", "stalled", "limit"][_trial - 1]
    _cycle = _p.diagnose_cycle() if _trial == 3 else None
    proof = _cycle is not None
    assert (_cycle is not None) == (_trial == 3)
    _attempts = [
        (a["strategy"], [a["rows"], a["work"], a["outcome"]])
        for a in _report["attempts"]
    ]
    _status = {
        "exhausted": "Every permitted slope is positive. The offset cancels on each edge. Trial 2 changes this assumption.",
        "checked": "The returned clock passed the original constraints. A decreasing time coordinate can carry each required pair.",
        "stalled": "The search stopped. The separate cycle query below proves impossibility by returning a closed walk.",
        "limit": "The request ran out of work. Trial 2 checks the same rules without that limit.",
    }
    _views = [mo.md(f"**{result}** · {_status[result]}")]
    if _attempts:
        _views.append(trace("Strategies tried", ["Rows", "Work", "Outcome"], _attempts))
    if _cycle is not None:
        _views.append(_cycle.plot().interactive())
    _views.extend(
        [
            mo.md("""
    `p.explain()` starts a fresh search. For the actual attempt, use
    `request = saved.request(explain=True)` and
    `request.run(lambda: saved.problem.solve(saved.solver))`. Inspect
    `request.explanation` after the call, including after a failure.
    A saved case preserves limits on work and workspace. It does not record
    elapsed time or a deadline.
    """),
            mo.accordion({"Saved case": mo.md(f"```json\n{_case.to_json()}\n```")}),
        ]
    )
    mo.vstack(_views)
    return (proof,)


@app.cell
def _(page):
    page.read(r"""
    Start with the [three kinds of scheduling evidence](22_conflicts.py). If
    the contradiction appears only for some inputs, [find a failing
    parameter](32_parameters.py).
    """)


@app.cell
def _(mo, proof):
    answer = mo.ui.radio(
        ["Yes", "No"],
        label="Does this trial include a proof that no strict order exists?",
    )
    expected = "Yes" if proof else "No"
    mo.as_html(answer)
    return answer, expected


@app.cell
def _(answer, expected, page):
    page.feedback(
        answer.value,
        expected,
        "Only trial 3 includes a separate cycle witness. The stalled report alone proves no such thing.",
        "Look for the closed path, independently of the search outcome.",
    )


if __name__ == "__main__":
    app.run()
