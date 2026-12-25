import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import icosa as ic
    import marimo as mo
    import diagrams
    from classroom import Lesson

    page = Lesson(63)
    return diagrams, ic, mo, page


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
def _(diagrams, k, local, out):
    diagrams.trace(
        "Inputs after the transfer and final outputs",
        range(8),
        [
            (name, [data.get(i) for i in range(8)])
            for name, data in zip(["D0", "D1", "Y"], [*local, out])
        ],
        focus={(0, k), (1, k), (2, k - 1)},
    )


@app.cell
def _(mo):
    mo.md(r"""
    ## Why one transfer suffices

    Green shows the original value, its copy and the output that needs it. On
    device 0 the largest index read is k. On device 1 the smallest possible read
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
