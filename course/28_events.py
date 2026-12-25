import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import figures as f
    import icosa as ic
    import marimo as mo
    import systems
    from classroom import Lesson

    page = Lesson(28)
    return f, ic, mo, page, systems


@app.cell
def _(page):
    page.intro(
        """
    Decode four photos on one device, send them over one link and
    resize them on a second device. Each stage takes one time step per photo.

    A blocking policy waits for each resize before starting the next decode.
    If stages overlap across photos, how many time steps can we save?
    """,
    )


@app.cell
def _(mo):
    mo.md(r"""
    ## Two reasons to wait

    The sender cannot transmit photo 1 before its decode finishes. It also
    cannot use a busy link. The first constraint follows the **data**. The
    second follows a **resource**. Both appear as edges in an event graph.

    Look down one column in each schedule to see which resources work
    together. A 128 MiB decoder buffer stays live through the end of Send.
    Follow one photo from Decode to Resize. When can its slot be reused?
    """)


@app.cell
def _(mo):
    control = mo.ui.slider(0, 3, value=1, show_value=True, label="Follow photo")
    mo.as_html(control)
    return (control,)


@app.cell
def _(blocking, control, overlap, systems):
    systems.pipeline(blocking, overlap, control.value)


@app.cell
def _(ic, mo):
    rules = """domain={Decode[i]:0<=i<4; Send[i]:0<=i<4; Resize[i]:0<=i<4}
    produce={Decode[i]->Send[i]}
    deliver={Send[i]->Resize[i]}
    decoder={Decode[i]->Decode[i+1]}
    link={Send[i]->Send[i+1]}
    resizer={Resize[i]->Resize[i+1]}"""

    def _plan(rules):
        waves = ic.Problem.parse(rules).wavefronts()
        assert waves.guarantees(ic.Relation("{ Decode[i]->Resize[i] : 0<=i<4 }"))
        return waves.memory({"Decode": (128 << 20, ["produce"])})

    blocking = _plan(rules + "\nwait={Resize[i]->Decode[i+1]}")
    overlap = _plan(rules)
    assert len(blocking.steps) == 12 and len(overlap.steps) == 6
    assert blocking.peak_bytes == 128 << 20
    assert overlap.peak_bytes == 256 << 20
    mo.show_code()
    return blocking, overlap


@app.cell
def _(f, overlap):
    f.inspect_plot(overlap.plot())


@app.cell
def _(mo):
    mo.md(r"""
    One ordered chain per resource prevents double booking. The blocking
    schedule adds a wait from each resize to the next decode. Dropping
    that wait saves six steps and costs one more 128 MiB slot.

    For $N$ photos the blocking order takes $3N$ steps. With overlap,
    the first result takes three steps and each later result adds one.
    This predicts $N+2$ steps under the unit-time assumption. A slower link
    would require a different timing model.
    """)


@app.cell
def _(mo):
    mo.md(r"""
    ## Latency and throughput

    **Latency** measures the wait for one result. **Throughput** counts
    results per unit of time once the pipeline is full. Here overlapping
    the stages keeps the first result at the end of step 2 but lets a new result
    finish every step afterwards. This only works if the source buffer
    remains valid until the transfer has completed.
    """)


@app.cell
def _(page):
    page.read(r"""
    Check the [shard boundaries](27_shards.py) first. Each required transfer
    adds an event that must finish before the receiving operation starts.
    """)


@app.cell
def _(mo):
    answer = mo.ui.radio(
        ["6 steps", "8 steps", "12 steps", "18 steps"],
        label="With overlap enabled, six photos and two decoder buffers, when can the last resize finish?",
    )
    expected = "8 steps"
    mo.as_html(answer)
    return answer, expected


@app.cell
def _(answer, expected, page):
    page.feedback(
        answer.value,
        expected,
        "The first photo takes three steps. Five more finish one per step.",
        "Count the fill time once. Then count the five remaining outputs.",
    )


if __name__ == "__main__":
    app.run()
