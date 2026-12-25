import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import icosa as ic
    import marimo as mo
    from classroom import Lesson

    page = Lesson(12)
    return ic, mo, page


@app.cell
def _(page):
    page.intro(
        """
    Two photos each need a decode followed by a resize.
    A trace shows `Resize[0]` before `Decode[1]`.
    Does every execution have to put them in that order?
    """,
    )


@app.cell
def _(mo):
    mo.md(r"""
    ## A schedule can leave choices open

    Think of two workers sharing a queue. Worker 0 can resize photo 0 as
    soon as it finishes decoding. Worker 1 may still be decoding photo 1.
    A **partial order** records the promises that hold no matter which
    worker finishes first.

    Read the matrix from row to column. A mark means the row operation
    must precede the column operation. D and R abbreviate decode and resize.
    Remove the order between photos. Which marks disappear together?
    """)


@app.cell
def _(mo):
    control = mo.ui.checkbox(
        value=False, label="Leave the two photo branches unordered"
    )
    mo.as_html(control)
    return (control,)


@app.cell
def _(order):
    from diagrams import trace as _trace

    _names = ["D0", "R0", "D1", "R1"]
    _index = {
        (op, i): 2 * i + phase
        for i in range(2)
        for phase, op in enumerate(["Decode", "Resize"])
    }
    _pairs = {(_index[a, i], _index[b, j]) for (a, [i]), (b, [j]) in order.pairs()}
    _trace(
        "Guaranteed order",
        _names,
        [
            (name, ["→" if (r, c) in _pairs else None for c in range(4)])
            for r, name in enumerate(_names)
        ],
        focus=_pairs,
    )


@app.cell
def _(control, ic):
    _photos = [ic.Set(f"{{ Decode[{i}]; Resize[{i}] }}") for i in range(2)]
    _sites = ic.Set("{ Decode[i] : 0 <= i < 2; Resize[i] : 0 <= i < 2 }")
    _read = ic.Relation("{ Decode[i] -> Resize[i] }").restrict(_sites, _sites)
    _problem = ic.Problem(_sites, _read)
    _clock = ic.Relation("{ Decode[i] -> [i,0]; Resize[i] -> [i,1] }").restrict(_sites)
    _root = ic.Schedule.from_map(_problem, _clock)
    schedule = _root.edit([ic.Edit.split(_photos, unordered=control.value)])
    order = schedule.order()
    _problem.check_order(order)
    _problem.check(schedule.schedule_map)
    _across = _photos[0].product(_photos[1])
    assert order == (_read if control.value else _read | _across)
    return order, schedule


@app.cell
def _(mo, order):
    mo.md(f"""
    A *split* groups the operations of a schedule into branches. Each filter
    in `photos` selects both operations on one photo.

    ```python
    split = ic.Edit.split(photos, unordered=control.value)
    schedule = root.edit([split])
    ```

    A sequence puts **every** operation of the first branch before the second.
    Unordered branches retain only the order inside each photo.

    The arrows show the **{len(order.pairs())} guaranteed pairs** from `schedule.order()`.
    A pair missing in both directions is incomparable. A single trace from
    `schedule.schedule_map` can still choose one direction.
    """)


@app.cell
def _(order):
    order.plot().interactive()


@app.cell
def _(mo):
    mo.md(r"""
    ## Why a trace can be misleading

    A **schedule tree** groups operations under decisions. A sequence node
    orders its children. An unordered node lets either child advance once
    its own prerequisites hold. Each photo still requires decode before
    resize. Ordering the two branches adds all four cross-photo pairs,
    including the pair in the question. A recorded execution chooses
    one way through the tree. Other executions may make different choices.
    """)


@app.cell
def _(page):
    page.read(r"""
    The distinction between a required order and a possible execution also
    matters for [event graphs](28_events.py). A trace can hide opportunities
    to overlap work.
    Try [editing several decisions together](72_rewrites.py).
    """)


@app.cell
def _(ic, mo, schedule):
    _pair = ic.Relation("{ Resize[0] -> Decode[1] }")
    answer = mo.ui.radio(
        ["Required", "Allowed but optional", "Forbidden"],
        label="What does this schedule say about running Resize[0] before Decode[1]?",
    )
    expected = "Required" if schedule.guarantees(_pair) else "Allowed but optional"
    mo.as_html(answer)
    return answer, expected


@app.cell
def _(answer, expected, page):
    page.feedback(
        answer.value,
        expected,
        "Both schedules allow photo 0 to finish first. Only the sequence requires that order.",
        "Check both directions. Each arrow is a promise shared by all executions of this schedule.",
    )


if __name__ == "__main__":
    app.run()
