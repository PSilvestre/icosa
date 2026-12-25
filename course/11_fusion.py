import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import icosa as ic
    import marimo as mo
    from classroom import Lesson

    page = Lesson(11)
    return ic, mo, page


@app.cell
def _(page):
    page.intro(
        """
    A gallery decodes four photos and resizes each one using its own decoded pixels.
    Each decoded photo occupies 128 MiB until its resize completes.
    Can changing the nesting of two loops shorten that wait?
    """,
    )


@app.cell
def _(mo):
    mo.md(r"""
    ## Two loops or one?

    In the first program every decode finishes before the first resize.
    In the second, each resize consumes its photo immediately.

    ```python
    for i in range(4):
        decode(i)
    for i in range(4):
        resize(i)

    for i in range(4):
        decode(i)
        resize(i)
    ```

    These are alternatives. Compare how long the first photo waits in
    each. In the trace, D means decode and R means resize. Green follows
    the same photo through both phases.
    """)


@app.cell
def _(mo):
    control = mo.ui.checkbox(value=False, label="Fuse the loops by photo")
    mo.as_html(control)
    return (control,)


@app.cell
def _(visits):
    from diagrams import trace as _trace

    _trace(
        "One event per position in the execution",
        range(len(visits)),
        [("Event", [s[0] + s[-2] for s in visits])],
        focus={(0, i) for i, s in enumerate(visits) if s.endswith("[0]")},
    )


@app.cell
def _(control, ic):
    _sites = ic.Set("{ Decode[i] : 0 <= i < 4; Resize[i] : 0 <= i < 4 }")
    _read = ic.Relation("{ Decode[i] -> Resize[i] }")
    _problem = ic.Problem(_sites, _read)
    _distributed = "{ Decode[i] -> [0,i]; Resize[i] -> [1,i] }"
    _fused = "{ Decode[i] -> [i,0]; Resize[i] -> [i,1] }"
    clock = ic.Relation(_fused if control.value else _distributed).restrict(_sites)
    _problem.check(clock)
    _ordered = sorted(clock.pairs(), key=lambda pair: pair[1][1])
    visits = [f"{name}[{i}]" for (name, [i]), _ in _ordered]
    _gaps = [
        visits.index(f"Resize[{i}]") - visits.index(f"Decode[{i}]") for i in range(4)
    ]
    assert _gaps == [1 if control.value else 4] * 4
    return clock, visits


@app.cell
def _(control, mo, visits):
    _order = "i, phase" if control.value else "phase, i"
    _trace = " → ".join(f"`{visit}`" for visit in visits)
    mo.md(f"""
    Phase 0 decodes and phase 1 resizes. **Distribution** gives each phase
    its own loop over photos. **Fusion** puts both operations inside one loop.
    In both cases `problem.check(clock)` enforces `Decode[i] → Resize[i]`.

    Read the timestamps in `[{_order}]` order. Follow photo 0 along this trace.

    {_trace}
    """)


@app.cell
def _(clock):
    clock.plot().interactive()


@app.cell
def _(mo):
    mo.md(r"""
    ## What makes fusion legal?

    For each photo, the decode must precede its own resize. Both programs
    satisfy that condition. If Resize[0] also read the decoded pixels of
    photo 1, the fused loop would read them before Decode[1] ran. A shorter
    lifetime helps only after the compiler has checked all the required edges.
    """)


@app.cell
def _(page):
    page.read(r"""
    How many decoded photographs are waiting for a resize at once? The answer
    determines the [peak storage](18_memory.py) of each version.
    """)


@app.cell
def _(mo, visits):
    answer = mo.ui.radio(
        ["0", "1", "2", "3"],
        label="How many other operations run between Decode[0] and Resize[0]?",
    )
    expected = str(visits.index("Resize[0]") - visits.index("Decode[0]") - 1)
    mo.as_html(answer)
    return answer, expected


@app.cell
def _(answer, expected, page):
    page.feedback(
        answer.value,
        expected,
        "Fusion resizes immediately. Distribution holds photo 0 through three more decodes.",
        "Count the operations strictly between the two visits to photo 0.",
    )


if __name__ == "__main__":
    app.run()
