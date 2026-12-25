import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import icosa as ic
    import marimo as mo
    from classroom import Lesson

    page = Lesson(28)
    return ic, mo, page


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

    Read one step at a time. Each number is a photo index. Look down a
    column to see which devices and links are active together. Then turn
    off overlap and find the empty slots introduced by waiting. With
    overlap, the bars count how many resources work in each step.
    """)


@app.cell
def _(mo):
    control = mo.ui.checkbox(value=True, label="Overlap different stages across photos")
    mo.as_html(control)
    return (control,)


@app.cell
def _(waves):
    from diagrams import trace as _trace

    _stages = ["Decode", "Send", "Resize"]
    _work = {
        (_stages.index(name), t): i
        for t, group in enumerate(waves.steps)
        for name, [i] in group
    }
    _steps = range(len(waves.steps))
    _trace(
        "Photo occupying each resource",
        _steps,
        [(name, [_work.get((r, t)) for t in _steps]) for r, name in enumerate(_stages)],
        ticks={(r, t): t for r, t in _work},
    )


@app.cell
def _(control, ic, mo):
    rules = """domain={Decode[i]:0<=i<4; Send[i]:0<=i<4; Resize[i]:0<=i<4}
    produce={Decode[i]->Send[i]}
    deliver={Send[i]->Resize[i]}
    decoder={Decode[i]->Decode[i+1]}
    link={Send[i]->Send[i+1]}
    resizer={Resize[i]->Resize[i+1]}"""
    if not control.value:
        rules += "\nwait={Resize[i]->Decode[i+1]}"
    pipeline = ic.Problem.parse(rules)
    waves = pipeline.wavefronts()
    mo.show_code()
    return (waves,)


@app.cell
def _(control, ic, mo, waves):
    storage = waves.memory({"Decode": (128 << 20, ["produce"])})
    duration = len(waves.steps)
    assert duration == (6 if control.value else 12)
    assert storage.peak_bytes == (256 if control.value else 128) << 20
    assert waves.guarantees(ic.Relation("{ Decode[i]->Resize[i] : 0<=i<4 }"))
    mo.vstack(
        [
            mo.md(f"""
        **{duration} steps · {storage.peak_bytes >> 20} MiB of live decoder outputs at peak.**

        One ordered chain per resource prevents double booking.
        A wave may run different resources together. A buffer stays live
        through its send, so a simultaneous decode needs another slot.
        Follow `Decode[1]` below to see when its slot is reused.
        """),
            ic.plot(waves, storage).interactive(),
        ]
    )


@app.cell
def _(mo):
    mo.md(r"""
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
    the stages keeps the first result at step three but lets a new result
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
        "The first photo finishes at step three. Five more finish one per step.",
        "Count the fill time once. Then count the five remaining outputs.",
    )


if __name__ == "__main__":
    app.run()
