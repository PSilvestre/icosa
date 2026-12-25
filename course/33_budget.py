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
    from diagrams import trace

    page = Lesson(33)
    return f, ic, mo, page, systems, trace


@app.cell
def _(page):
    page.intro(r"""
    A writer produces N vectors. Each has N entries of 16 bytes.
    Its reader must consume the vector before we can reuse its slot.
    How much capacity buys one schedule for **every** N from 1 to 4?

    ## A maximum over inputs

    Writing all vectors first keeps N vectors live. Reading each immediately
    needs just one. The two peaks are 16N² and 16N bytes. Which is a lower
    bound for all legal schedules? Red cells exceed the proposed budget.

    The search can change the relative time of writer and reader. It checks
    one shared affine clock against all four inputs.
    """)


@app.cell
def _(mo):
    control = mo.ui.slider(
        1, 6, step=1, value=4, show_value=True, label="Capacity in units of 16 bytes"
    )
    mo.as_html(control)
    return (control,)


@app.cell
def _(control, f, mo, systems, trace):
    from models import fit as _fit

    _cap = 16 * control.value
    _reserved, _clock = _fit(_cap)
    result = _clock is not None
    assert result == (_cap >= 64)
    assert _reserved == 64
    _rows = [
        ("Separate", [16 * n * n for n in range(1, 5)]),
        ("Interleaved", [16 * n for n in range(1, 5)]),
    ]
    _over = {
        (r, c)
        for r, (_, values) in enumerate(_rows)
        for c, v in enumerate(values)
        if v > _cap
    }
    _msg = (
        "Icosa checked the chosen clock against the original flow rule."
        if result
        else "Even one vector at N = 4 exceeds the budget."
    )
    _views = [
        trace(
            "Bytes in use by input size",
            [f"N = {n}" for n in range(1, 5)],
            _rows,
            errors=_over,
        ),
        mo.md(f"""
    **{_cap} bytes available.** The smallest reservation found is {_reserved} bytes.
    {_msg}

    The model passes a serial machine, a slot budget and the context
    `1 <= N <= 4` to `ic.rank` as a ranked family.
    The cap applies to reserved slots, including idle ones. All vectors
    at one binding have equal size, so here the best reservation matches
    the worst live peak. The time order is checked symbolically. The memory
    guarantee stops at N = 4.
    """),
    ]
    if result:
        _views.append(
            f.study(
                "When does the next write get a free slot?",
                systems.allocation("Checked clock at N = 4", _clock.bind(N=4), 64),
                "Read left to right. W writes a vector and R reads it. "
                "The highlighted pair shows when vector 0 occupies its slot.",
            )
        )
        _views.append(f.inspect_plot(_clock.plot({"N": 4})))
    mo.vstack(_views)
    return (result,)


@app.cell
def _(page):
    page.read(r"""
    Check the [live ranges and reserved slots](18_memory.py) separately. A cap
    on the allocation must cover even the slots that happen to be idle.
    """)


@app.cell
def _(mo, result):
    answer = mo.ui.radio(
        ["Yes", "No"], label="Does the budget fit every input in the context?"
    )
    expected = "Yes" if result else "No"
    mo.as_html(answer)
    return answer, expected


@app.cell
def _(answer, expected, page):
    page.feedback(
        answer.value,
        expected,
        "The four-entry vector needs 64 bytes. One slot of that size suffices for immediate consumption.",
        "Check N = 4 even if smaller inputs fit.",
    )


if __name__ == "__main__":
    app.run()
