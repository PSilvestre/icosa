import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import diagrams
    import icosa as ic
    import marimo as mo
    from classroom import Lesson

    page = Lesson(72)
    return diagrams, ic, mo, page


@app.cell
def _(page):
    page.intro(r"""
    Three operations form a chain A[0] → A[1] → A[2]. An editor moves the first
    operation to the end and then puts the chain back in order. Should it reject
    the first drag immediately?

    ## Separate a draft from a committed schedule

    A **group** contains the instances reaching a node in a schedule tree. A path
    is a list of child numbers, starting at the root `[]`. Its filter tells us
    which operations belong there. Splitting the work creates three children in
    sequence.

    In a **batch** the next edit addresses the draft produced by the previous
    edit. Moving the first child after the last produces A1, A2, A0. To recover
    A0, A1, A2 we must select draft children 2, 0, 1. Try leaving out that repair.
    """)


@app.cell
def _(mo):
    control = mo.ui.checkbox(value=False, label="Omit the repair")
    mo.as_html(control)
    return (control,)


@app.cell
def _(control, ic, mo):
    work = ic.Set("{A[i]:0<=i<3}")
    chain = ic.Relation("{A[i]->A[i+1]:0<=i<2}")
    problem = ic.Problem(work, chain)
    clock = ic.Relation("{A[i]->[i]}").restrict(work)
    root = ic.Schedule.from_map(problem, clock)
    children = [ic.Set(f"{{A[{i}]}}") for i in range(3)]
    before = root.edit([ic.Edit.split(children)])
    move = ic.Rewrite.graft([0], [2], after=True)
    repair = ic.Rewrite.reorder([], [2, 0, 1])
    edits = [move] if control.value else [move, repair]
    try:
        after = before.rewrite(edits)
    except ic.Violation:
        after = None
    assert (after is None) == control.value
    assert before.groups()[1].filter == children[0]
    if after is not None:
        problem.check(after)
        assert after.order() == before.order()
    mo.show_code()
    return after, before


@app.cell
def _(after, before, diagrams):
    def _operations(schedule):
        return [
            f"{name}{i}"
            for g in schedule.groups()
            if g.path
            for name, [i] in g.filter.points()
        ]

    _old = _operations(before)
    _result = _operations(after) if after is not None else _old
    diagrams.trace(
        "Which operation occupies each child position?",
        ["[0]", "[1]", "[2]"],
        [
            ("Original", _old),
            ("Draft", _old[1:] + _old[:1]),
            ("Accepted" if after is not None else "Retained", _result),
        ],
        errors={(1, 2)},
        focus={(2, 0)},
    )


@app.cell
def _(mo):
    mo.md(r"""
    ## Which checks happen when?

    The red cell marks the displaced producer. Its consumer A[1] now precedes it.
    The draft alone fails the required order. Submitting the repair in the same
    call gives a valid final order. The original schedule remains available after
    either outcome.

    Atomicity lets the editor change several related decisions together. A path
    must still exist at the moment it is used. Trying a permutation that repeats a
    child is a malformed edit, even if a later operation would discard that
    branch.

    A group can branch as a sequence or as an unordered set. Simply making this
    sequence unordered would also lose the chain. The scheduler has to preserve
    each required pair in every allowed execution.
    """)


@app.cell
def _(page):
    page.read(r"""
    Start with [the promises made by a split](12_trees.py), then [edit one
    band](73_bands.py).
    """)


@app.cell
def _(mo):
    answer = mo.ui.radio(
        ["[0]", "[1]", "[2]"], label="After moving A0 after A2, which path reaches A0?"
    )
    expected = "[2]"
    mo.as_html(answer)
    return answer, expected


@app.cell
def _(answer, expected, page):
    page.feedback(
        answer.value,
        expected,
        "A path describes the current position. The moved operation is last.",
        "Write the draft order from left to right.",
    )


if __name__ == "__main__":
    app.run()
