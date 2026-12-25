import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import figures as f
    import icosa as ic
    import marimo as mo
    from classroom import Lesson

    page = Lesson(75)
    return f, ic, mo, page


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
    bound = ic.Bound(old, original)
    larger = work | ic.Set("{S[]}")
    before = control.value
    rule = ic.Relation("{S[]->A[]}" if before else "{A[]->S[]}")
    problem = ic.Problem(larger, rule)
    clock = ic.Relation("{S[]->[0];A[]->[1]}" if before else "{A[]->[0];S[]->[1]}")
    candidate = ic.Schedule.from_map(problem, clock)
    writes = ic.Relation("{S[]->T[]}")
    effects = ic.Accesses(must_writes=writes).analyze(larger, candidate.times)
    place = ic.Relation("{[]->S[]}")
    extended = bound.extend(candidate, place, 0, effects)
    result = extended.schedule
    assert result.guarantees(rule)
    assert bound.schedule.map().domain() == work
    problem.check(result)
    marked = extended.edit([ic.Edit.mark("status")])
    problem.check(marked.schedule)
    assert marked.schedule.order() == result.order()
    assert marked.schedule.map() == result.map()
    assert marked.effects.live_out == extended.effects.live_out
    mo.show_code()
    return bound, marked, writes


@app.cell
def _(bound, f, marked, writes):
    _panels = []
    for _title, _bound in (("Original", bound), ("Extended", marked)):
        _schedule = _bound.schedule
        _map = sorted(_schedule.map().pairs(), key=lambda pair: pair[1][1])
        _rows = "".join(
            f.row(f.th(f"{name}[]") + f.td(time, "done focus" if name == "S" else ""))
            for (name, _), (_, time) in _map
        )
        _pairs = [f"{a}[] → {b}[]" for (a, _), (b, _) in _schedule.order().pairs()]
        _panels.append(
            f.panel(
                _title,
                f.table(_title + " time map", ["Operation", "Time"], _rows),
                "Guaranteed order · " + (", ".join(_pairs) or "No pairs"),
            )
        )
    (_source, _), (_target, _) = writes.pairs()[0]
    _marks = ", ".join(name for _, name in marked.schedule.groups()[0].marks)
    f.study(
        "What does the new statement change?",
        f.pair(*_panels),
        f"<b>Memory effect</b> · {_source}[] writes {_target}[]. "
        f"<b>Tree mark</b> · <code>{_marks}</code> names the group.",
        "The mark leaves the time map, guaranteed order and checked store intact.",
    )


@app.cell
def _(mo):
    mo.md(r"""
    ## What the proof depends on

    The same root placement works in both cases. It cannot tell us whether T
    indicates readiness or completion. That decision came from the specified edge.
    If a reader consumes the status, its read and the required order must enter
    the model too.

    The original schedule still covers A alone. The new `Bound` retains the checked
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
