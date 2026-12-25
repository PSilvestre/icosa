import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import figures as f
    import icosa as ic
    import marimo as mo
    from classroom import Lesson
    from diagrams import trace

    page = Lesson(31)
    return f, ic, mo, page, trace


@app.cell
def _(page):
    page.intro(r"""
    A suffix sum runs from right to left. We need U[3] before U[2], then
    U[1], then U[0]. A compiler reports that it found no schedule.
    How much can we learn by repeating the search?

    ## Keep the evidence with the question

    A **case** records the domain, named rules, solver and work limits.
    An **attempt** is one strategy tried during that search. Work measures
    internal operations. Compare the work limit in each trial with the
    work the selected strategy actually spent.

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
def _(ic):
    from models import replay as _replay

    _rules = "domain={U[i]:0<=i<4}\nprev={U[i]->U[i-1]}"
    trials = []
    for _trial in range(1, 5):
        _wrap = _trial == 3
        _p = ic.Problem.parse(_rules + ("\nwrap={U[0]->U[3]}" if _wrap else ""))
        _solver = "shared" if _trial == 1 else "pluto"
        _limit = 0 if _trial == 4 else 10000
        _case = ic.Case(_p, _solver, limit=_limit)
        _report = _replay(ic.Case.from_json(_case.to_json()))
        assert (
            _report["outcome"]
            == ["exhausted", "checked", "stalled", "limit"][_trial - 1]
        )
        _cycle = _p.diagnose_cycle()
        assert (_cycle is not None) == _wrap
        trials.append((_solver, _limit, _case, _report, _cycle))
    return (trials,)


@app.cell
def _(control, f, mo, trace, trials):
    _trial = control.value
    _rows = []
    for _n, (_solver, _limit, _, _report, _cycle) in enumerate(trials, 1):
        _rules = "closed" if _cycle is not None else "chain"
        _style = "now" if _n == _trial else ""
        _cells = [_solver, f"{_limit:,}", _report["outcome"]]
        _rows.append(
            f.row(f.th(f"{_n} · {_rules}") + "".join(f.td(v, _style) for v in _cells))
        )
    _comparison = f.study(
        "Which trial proves a contradiction?",
        f.table(
            "Search trials",
            ["Rules", "Solver", "Work cap", "Result"],
            "".join(_rows),
            "cost",
        ),
        "Only trial 3 adds the closing edge. Trial 4 keeps the rules and solver of trial 2 but allows zero work.",
    )
    _, _, _case, _report, _cycle = trials[_trial - 1]
    result = _report["outcome"]
    proof = _cycle is not None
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
    _views = [_comparison, mo.md(f"**Trial {_trial} · {result}** · {_status[result]}")]
    if _attempts:
        _views.append(trace("Strategies tried", ["Rows", "Work", "Outcome"], _attempts))
    if _cycle is not None:
        _edges = _cycle.witnesses
        _path = [_edges[0].before, *(edge.after for edge in _edges)]
        _views.append(
            mo.md("**Cycle witness** · " + " → ".join(f"U[{i}]" for _, [i] in _path))
        )
        _views.append(f.inspect_plot(_cycle.plot()))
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
