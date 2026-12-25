import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import figures
    import icosa as ic
    import marimo as mo
    from classroom import Lesson

    page = Lesson(6)
    return figures, ic, mo, page


@app.cell
def _(page):
    page.intro(
        """
    Three writes reuse one slot. `W[0]` stores 10 in `X[0]`, `W[1]` stores
    20 and `W[2]` stores 30. A single read `R[]` takes a snapshot.
    What value does it see if we move it between writes?
    """,
    )


@app.cell
def _(mo):
    mo.md(r"""
    ## The slot has a history

    Imagine pausing the program immediately after each event. The slot has
    one address throughout, but it contains a different **version** after
    each write. A read copies whichever version is current at its time.

    Move the read between the writes. The green pair marks the supplying
    write and the read. Follow the contents of X across the lower row,
    including the times at which nothing changes.
    """)


@app.cell
def _(mo):
    control = mo.ui.slider(
        1, 3, step=1, value=2, show_value=True, label="Writes before R"
    )
    mo.as_html(control)
    return (control,)


@app.cell
def _(flow, time):
    from diagrams import trace as _trace

    (_, [_writer]), _ = flow.pairs()[0]
    _trace(
        "One slot over six ticks",
        range(6),
        [
            (
                "Event",
                [
                    "R" if t == time else f"W[{t // 2}]" if t % 2 == 0 else None
                    for t in range(6)
                ],
            ),
            ("X[0]", [10 * (1 + t // 2) for t in range(6)]),
        ],
        focus={(0, 2 * _writer), (0, time)},
    )


@app.cell
def _(mo):
    mo.md("""
    Empty brackets mark an operation that runs once. Record the original
    execution order by giving each operation a **timestamp**. Smaller times
    run first. The writes take times 0, 2 and 4, leaving gaps for the read.

    `must_writes` lists writes that definitely happen. Each access points
    to the slot. Icosa combines these accesses with the times to find
    the write that supplies the read.
    """)


@app.cell
def _(control, ic, mo):
    work = ic.Set("{ W[i] : 0 <= i < 3; R[] }")
    time = 2 * control.value - 1
    order = ic.Relation(f"{{ W[i] -> [2*i] : 0 <= i < 3; R[] -> [{time}] }}")
    access = ic.Accesses(
        must_writes=ic.Relation("{ W[i] -> X[0] : 0 <= i < 3 }"),
        reads=ic.Relation("{ R[] -> X[0] }"),
    )
    flow = access.analyze(work, ic.Times(order)).raw
    mo.show_code()
    return flow, time


@app.cell
def _(control, flow, mo, time):
    assert flow.pairs() == [(("W", [control.value - 1]), ("R", []))]
    mo.md(f"""
    **R runs at time {time}.** The last write before the read supplies its value.
    In the notebook’s full graph an arrow connects these two operations.
    This is a **flow dependence**, also called read after write (RAW).
    Earlier writes to that slot have already been overwritten.
    """)


@app.cell
def _(figures, flow):
    figures.inspect_plot(flow.plot())


@app.cell
def _(mo):
    mo.md(r"""
    ## How a compiler finds the source

    First collect all writes to the same location that ran before the read.
    Then choose the one latest in the original order. At time 3 both
    writes 0 and 1 qualify, but write 1 replaced write 0 at time 2.
    A transformation that moves the read across write 1 changes the
    snapshot even though the read still names exactly the same address.
    """)


@app.cell
def _(page):
    page.read(r"""
    When different writes share an address, changing the order can change the
    answer. Follow the same idea through [a buffer reused by a later
    operation](19_reuse.py).
    """)


@app.cell
def _(flow, mo):
    (_name, [_i]), _reader = flow.pairs()[0]
    _values = ["10", "20", "30"]
    expected = _values[_i]
    answer = mo.ui.radio(_values, label="Which value does R copy?")
    mo.as_html(answer)
    return answer, expected


@app.cell
def _(answer, control, expected, page):
    page.feedback(
        answer.value,
        expected,
        f"W[{control.value - 1}] has just stored {expected}. Later writes cannot change the snapshot.",
        "Put the read among times 0, 2 and 4. Find the write immediately before it.",
    )


if __name__ == "__main__":
    app.run()
