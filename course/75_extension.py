import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import icosa as ic
    import marimo as mo
    import diagrams
    from classroom import Lesson

    page = Lesson(75)
    return diagrams, ic, mo, page


@app.cell
def _(page):
    page.intro(r"""
    A stage A computes a result. We want to insert a bookkeeping operation S that
    writes a private status cell T. Should it initialize T before A, or record
    completion after A?

    ## Describe the extra work

    An **extension** introduces an instance with no counterpart in the old
    program. Here the original model exposes no memory accesses. The new one must
    account for the store S → T. We assume T is fresh and private, and that A
    neither reads nor writes it.

    The **placement** assigns the new instance to a prefix of the old clock. At
    depth zero the only prefix is the empty tuple. This says where S belongs in
    the tree. An explicit ordering rule specifies which event should run first.
    Switch between initialization and completion.
    """)


@app.cell
def _(mo):
    control = mo.ui.checkbox(value=False, label="Initialize before A")
    mo.as_html(control)
    return (control,)


@app.cell
def _(control, ic, mo):
    work = ic.Set("{A[]}")
    old = ic.Schedule.from_map(ic.Problem(work, []), ic.Relation("{A[]->[0]}"))
    original = ic.Accesses().analyze(work, old.times)
    bound = old.bind_effects(original)
    larger = work | ic.Set("{S[]}")
    before = control.value
    rule = ic.Relation("{S[]->A[]}" if before else "{A[]->S[]}")
    problem = ic.Problem(larger, rule)
    clock = ic.Relation("{S[]->[0];A[]->[1]}" if before else "{A[]->[0];S[]->[1]}")
    candidate = ic.Schedule.from_map(problem, clock)
    writes = ic.Relation("{S[]->T[]}")
    effects = ic.Accesses(must_writes=writes).analyze(larger, candidate.times)
    place = ic.Relation("{[]->S[]}")
    result = bound.rewrite([ic.Rewrite.extend(candidate, place, 0, effects)])
    assert result.has_effects and result.guarantees(rule)
    assert bound.schedule_map.domain() == work
    problem.check(result)
    mo.show_code()
    return (result,)


@app.cell
def _(diagrams, result):
    _events = {t: name for (name, _), (_, [t]) in result.schedule_map.pairs()}
    diagrams.trace(
        "One new store, placed at the root",
        ["Tick 0", "Tick 1"],
        [
            ("Operation", [_events[t] for t in range(2)]),
            ("Writes", ["T" if _events[t] == "S" else None for t in range(2)]),
        ],
        focus={(1, t) for t, name in _events.items() if name == "S"},
    )


@app.cell
def _(mo):
    mo.md(r"""
    ## What the proof depends on

    The same root placement works in both cases. It cannot tell us whether T
    indicates readiness or completion. That decision came from the specified edge.
    If a reader consumes the status, its read and the required order must enter
    the model too.

    The original schedule still covers A alone. The result retains the checked
    effects for later edits. A subsequent expansion cannot relabel this store as a
    pure read to justify making copies.

    The check reasons from the supplied model. It cannot discover an undeclared
    alias between T and the result of A. A compiler must establish that separation
    before proposing the rewrite.
    """)


@app.cell
def _(page):
    page.read(r"""
    Compare [duplicating an existing read](74_expansion.py) with [two logical
    locations sharing storage](54_aliases.py).
    """)


@app.cell
def _(mo):
    answer = mo.ui.radio(
        ["The empty prefix", "The edge A before S", "The name T"],
        label="At depth zero, what makes S a completion marker?",
    )
    expected = "The edge A before S"
    mo.as_html(answer)
    return answer, expected


@app.cell
def _(answer, expected, page):
    page.feedback(
        answer.value,
        expected,
        "Only that edge forces the store to follow the work.",
        "The placement is identical for both choices.",
    )


if __name__ == "__main__":
    app.run()
