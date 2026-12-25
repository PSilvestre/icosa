import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import figures as f
    import icosa as ic
    import marimo as mo
    from classroom import Lesson

    page = Lesson(63)
    return f, ic, mo, page


@app.cell
def _(page):
    page.intro(r"""
    Split eight input values at position k. Device 0 owns positions below k.
    Device 1 owns the rest. Output i adds inputs i and i+1, and runs on the owner
    of input i. Which values must cross the boundary?

    ## Ask each device what it lacks

    Write a relation from each output to its device. Reverse it to get that
    device’s outputs, then follow their reads. The result is a set of required
    input positions per device. Subtract the inputs already present.

    For k = 4, output 3 runs on device 0 and reads X[3] and X[4]. The second read
    crosses the cut. Slide the cut before running the arithmetic by hand.
    """)


@app.cell
def _(mo):
    control = mo.ui.slider(
        1, 7, step=1, value=4, show_value=True, label="First position on device 1"
    )
    mo.as_html(control)
    return (control,)


@app.cell
def _(control, ic, mo):
    k = control.value
    x = [1, 4, 2, 5, 8, 0, 3, 7]
    owner = ic.Relation(f"{{ X[i]->D[0]:0<=i<{k}; X[i]->D[1]:{k}<=i<8 }}")
    place = ic.Relation("{ Y[i]->X[i]:0<=i<7 }").then(owner)
    reads = ic.Relation("{ Y[i]->X[i]:0<=i<7; Y[i]->X[i+1]:0<=i<7 }")
    missing = place.T.then(reads) - owner.T
    assert missing == ic.Relation(f"{{ D[0]->X[{k}] }}")
    local = [{}, {}]
    for (_, [i]), (_, [d]) in owner.pairs():
        local[d][i] = x[i]
    for (_, [d]), (_, [i]) in missing.pairs():
        local[d][i] = local[1 - d][i]
    out = {}
    for (_, [i]), (_, [d]) in place.pairs():
        out[i] = local[d][i] + local[d][i + 1]
    assert out == {i: x[i] + x[i + 1] for i in range(7)}
    mo.show_code()
    return k, local, out


@app.cell
def _(f, k, local, out):
    _styles = {(0, k): "read", (1, k): "done", (2, k - 1): "now"}
    _rows = []
    for _r, (_name, _data) in enumerate(
        zip(["D0", "D1", "Y"], [*local, out], strict=True)
    ):
        _cells = "".join(
            f.td(_data[i], _styles.get((_r, i), "")) if i in _data else f.td("", "off")
            for i in range(8)
        )
        _rows.append(f.row(f.th(_name) + _cells))
    f.study(
        "Which output needs a copy?",
        f.table(
            "Inputs after transfer and final outputs", ["i", *range(8)], "".join(_rows)
        )
        + f.key(("Original", "done"), ("Remote copy", "read"), ("Output", "now")),
        f"D1 sends X[{k}] = {local[1][k]} to D0. The copy supplies "
        f"<b>Y[{k - 1}] = {local[0][k - 1]} + {local[0][k]} = {out[k - 1]}</b>.",
    )


@app.cell
def _(mo):
    mo.md(r"""
    ## Why one transfer suffices

    On device 0 the largest index read is k. On device 1 the smallest possible read
    is k. At k = 7 device 1 produces no outputs but still supplies the final
    input.

    These extra boundary values form a **halo**. With immutable input we may copy
    once, wait for arrival, then run all outputs. If the owner updates X[k]
    between passes, a replica at the right address may contain the wrong version.
    The next consumer must wait for the refreshed value.

    The Python dictionaries simulate separate memories. They check the value and
    the destination of the transfer. Latency and overlap require a model of events
    on a particular machine.
    """)


@app.cell
def _(page):
    page.read(r"""
    Trace the [communication events](28_events.py) or change [the
    layout](26_layouts.py) and ask the same question again.
    """)


@app.cell
def _(mo):
    answer = mo.ui.radio(
        ["k−1", "k", "k+1"], label="Which output needs a remote input at cut k?"
    )
    expected = "k−1"
    mo.as_html(answer)
    return answer, expected


@app.cell
def _(answer, expected, page):
    page.feedback(
        answer.value,
        expected,
        "Its right neighbour is the first position across the cut.",
        "Find the last output on device 0.",
    )


if __name__ == "__main__":
    app.run()
