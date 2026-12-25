import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import figures as f
    import icosa as ic
    import marimo as mo
    from classroom import Lesson

    page = Lesson(11)
    return f, ic, mo, page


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

    Compare how long the first photo waits in each loop. In the traces,
    D means decode and R means resize. The boxes follow photo 0.
    """)


@app.cell
def _(mo):
    control = mo.ui.checkbox(value=False, label="Fuse the loops by photo")
    mo.as_html(control)
    return (control,)


@app.cell
def _(cases, f, selected):
    _rows = ""
    for _name, (_, _visits, _peak) in cases.items():
        _events = "".join(
            f.td(event, "done focus" if event in ("D0", "R0") else "")
            for event in _visits
        )
        _gap = _visits.index("R0") - _visits.index("D0") - 1
        _rows += f.panel(
            _name + (" · selected" if _name == selected else ""),
            f.table(_name + " order", list(range(len(_visits))), f.row(_events)),
            f"{_gap} intervening operations · {_peak} MiB peak",
        )
    f.study(
        "How long does photo 0 wait?",
        _rows,
        "Each column is one operation. Each decode holds 128 MiB until its resize finishes.",
        "Distribution keeps all four decoded photos at once. Fusion needs room for one.",
    )


@app.cell
def _(ic):
    _sites = ic.Set("{ Decode[i] : 0 <= i < 4; Resize[i] : 0 <= i < 4 }")
    _read = ic.Relation("{ Decode[i] -> Resize[i] }")
    _problem = ic.Problem(_sites, [ic.Rule.before("read", _read)])
    cases = {}
    for _name, _rule in (
        ("Distributed", "{ Decode[i] -> [0,i]; Resize[i] -> [1,i] }"),
        ("Fused", "{ Decode[i] -> [i,0]; Resize[i] -> [i,1] }"),
    ):
        _clock = ic.Relation(_rule).restrict(_sites)
        _problem.check(_clock)
        _plan = ic.Schedule.from_map(_problem, _clock).instantiate()
        _memory = _plan.memory({"Decode": (128 << 20, ["read"])})
        _peak = _memory.peak_bytes >> 20
        _ordered = sorted(_clock.pairs(), key=lambda pair: pair[1][1])
        _visits = [f"{op[0]}{i}" for (op, [i]), _ in _ordered]
        _gaps = [_visits.index(f"R{i}") - _visits.index(f"D{i}") for i in range(4)]
        assert _gaps == [1 if _name == "Fused" else 4] * 4
        assert _peak == (128 if _name == "Fused" else 512)
        cases[_name] = _clock, _visits, _peak
    return (cases,)


@app.cell
def _(cases, control):
    selected = "Fused" if control.value else "Distributed"
    clock, visits, _ = cases[selected]
    return clock, selected, visits


@app.cell
def _(control, mo, selected):
    _order = "i, phase" if control.value else "phase, i"
    mo.md(f"""
    Phase 0 decodes and phase 1 resizes. **Distribution** gives each phase
    its own loop over photos. **Fusion** puts both operations inside one loop.
    In both cases `problem.check(clock)` enforces `Decode[i] → Resize[i]`.

    **{selected} order.** Read the timestamps in `[{_order}]` order.
    """)


@app.cell
def _(clock, f):
    f.inspect_plot(clock.plot())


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
def _(mo, selected, visits):
    answer = mo.ui.radio(
        ["0", "1", "2", "3"],
        label=f"{selected} order. How many operations run between Decode[0] and Resize[0]?",
    )
    expected = str(visits.index("R0") - visits.index("D0") - 1)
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
