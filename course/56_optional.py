import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import icosa as ic
    import marimo as mo
    import diagrams
    from classroom import Lesson

    page = Lesson(56)
    return diagrams, ic, mo, page


@app.cell
def _(page):
    page.intro(r"""
    A sets X to 2. B might replace it by 9. C reads X. All three events occur in
    that order. Can we replace C’s load by the constant 9?

    ## Reason about all allowed executions

    A **must-write** certainly changes the location when its instance executes. A
    **may-write** allows a change. The analysis must keep both outcomes when it
    cannot decide the branch.

    Write down one row for each choice at B. A writer **may** supply C if it does
    so in at least one row. It **must** supply C if it does so in every row. Now
    make B unconditional. Which source disappears altogether?
    """)


@app.cell
def _(mo):
    control = mo.ui.checkbox(value=False, label="B definitely writes")
    mo.as_html(control)
    return (control,)


@app.cell
def _(control, ic, mo):
    certain = control.value
    time = ic.Relation("{A[]->[0];B[]->[1];C[]->[2]}")
    a = ic.Relation("{A[]->X[0]}")
    b = ic.Relation("{B[]->X[0]}")
    access = ic.Accesses(
        reads=ic.Relation("{C[]->X[0]}"),
        must_writes=(a | b) if certain else a,
        may_writes=None if certain else b,
    )
    facts = access.analyze(time.domain(), ic.Times(time))
    possible = {p[0] for p, _ in facts.may.pairs()}
    definite = {p[0] for p, _ in facts.must.pairs()}
    assert possible == ({"B"} if certain else {"A", "B"})
    assert definite == ({"B"} if certain else set())
    mo.show_code()
    return certain, definite, possible


@app.cell
def _(certain, definite, diagrams, mo, possible):
    _rows = [("B writes", [2, 9, 9])]
    if not certain:
        _rows.insert(0, ("B skips", [2, 2, 2]))
    mo.vstack(
        [
            diagrams.trace(
                "Value of X along each possible execution",
                ["After A", "After B", "C sees"],
                _rows,
                focus={(r, 2) for r in range(len(_rows))},
            ),
            mo.md(
                f"Possible writers **{', '.join(sorted(possible))}**. Guaranteed writer **{', '.join(definite) or 'none'}**."
            ),
        ]
    )


@app.cell
def _(mo):
    mo.md(r"""
    ## Derive the conservative answer

    For a fixed execution, collect writes to the requested address before C and
    keep only the latest. An intervening definite write eliminates all earlier
    candidates to that address. An intervening optional write cannot do that,
    because it might skip the assignment. In the example the union of possible
    sources contains A and B. Their intersection is empty.

    A possible source is **not** a promise that the corresponding path happens. If
    two optional writes depend on correlated conditions, treating their choices
    independently can add infeasible combinations. This is safe for ruling out an
    optimization, but it can cost opportunities.

    The definite sources are included in the possible sources. Icosa keeps the
    location with each flow fact, so we can reason about each read separately
    before deriving statement order.
    """)


@app.cell
def _(page):
    page.read(r"""
    Compare [two unordered writers](59_ambiguity.py), where the uncertainty comes
    from the order, with [a runtime branch](35_guards.py).
    """)


@app.cell
def _(mo):
    answer = mo.ui.radio(
        ["Yes", "No"],
        label="If B is optional, is C guaranteed to read some initialized value?",
    )
    expected = "Yes"
    mo.as_html(answer)
    return answer, expected


@app.cell
def _(answer, expected, page):
    page.feedback(
        answer.value,
        expected,
        "A initializes the location on every path. The identity of the last writer can still vary.",
        "Separate existence of a source from certainty about its identity.",
    )


if __name__ == "__main__":
    app.run()
