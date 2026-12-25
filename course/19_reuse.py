import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import figures as f
    import icosa as ic
    import marimo as mo
    from classroom import Lesson

    page = Lesson(19)
    return f, ic, mo, page


@app.cell
def _(page):
    page.intro(
        """
    `Decode` produces one photo. `Preview` reads its original colors and
    `Tint` can overwrite each pixel after reading it. Can the original
    buffer become the tinted output? This transfer is called **donation**.
    """,
    )


@app.cell
def _(mo):
    mo.md(r"""
    ## One array, two versions

    Both Preview and Tint need the original pixel. Tint computes a new
    value. **In-place** execution lets Tint write it back to the same address.
    With two buffers the old version can remain intact no matter which
    reader runs first.

    Try writing in place in both orders. The **Slot** row shows the version
    after each event. The **Preview sees** row shows only the read.
    Red marks a preview that
    would receive the wrong version. The original data edges alone cannot
    detect this mistake.
    """)


@app.cell
def _(mo):
    control = mo.ui.checkbox(value=False, label="Run Preview before Tint")
    mo.as_html(control)
    return (control,)


@app.cell
def _(check):
    from diagrams import trace as _trace

    _ops = (
        ["Decode", "Preview", "Tint"] if check.safe else ["Decode", "Tint", "Preview"]
    )
    _trace(
        "What an in-place write would leave behind",
        _ops,
        [
            (
                "Slot",
                ["original" if t < _ops.index("Tint") else "tinted" for t in range(3)],
            ),
            (
                "Preview sees",
                [
                    ("original" if check.safe else "tinted")
                    if op == "Preview"
                    else None
                    for op in _ops
                ],
            ),
        ],
        errors=set() if check.safe else {(1, 2)},
        focus={(1, 1)} if check.safe else set(),
    )


@app.cell
def _(ic, mo):
    ports = {
        "preview": ic.Relation("{ Preview[] -> Decode[] }"),
        "tint": ic.Relation("{ Tint[] -> Decode[] }"),
    }
    candidate = ic.StorageAnalysis(ports).donation("tint")
    assert candidate is not None
    assert candidate.required_orders() == ic.Relation("{ Preview[] -> Tint[] }")
    mo.md("""
    Each port maps a reader to the version it uses. Include **every**
    reader, including the completion of any asynchronous copy.
    Here both ports use the same decoded version.

    ```python
    candidate = ic.StorageAnalysis(ports).donation("tint")
    check = candidate.check(ic.Times(clock))
    ```

    Both data edges start at Decode. Donation adds a requirement between
    the readers. Compare their order in the trace.
    """)
    return candidate, ports


@app.cell
def _(candidate, control, f, ic, ports):
    _problem = ic.Problem(
        ic.Set("{ Decode[]; Preview[]; Tint[] }"),
        [ic.Rule.before(name, read.T) for name, read in ports.items()],
    )
    _preview = 1 if control.value else 2
    _clock = ic.Relation(
        f"{{ Decode[] -> [0]; Preview[] -> [{_preview}]; Tint[] -> [{3 - _preview}] }}"
    )
    _problem.check(_clock)
    check = candidate.check(ic.Times(_clock))
    assert check.safe == control.value
    f.inspect_plot(ic.plot(_problem, _clock))
    return (check,)


@app.cell
def _(check, mo):
    mo.md(f"""
    Both readers run after Decode. The extra storage check reports
    **{check.status}**. To reuse the buffer, Tint must be its last reader.
    Otherwise Preview could see the new colors.
    """)


@app.cell
def _(mo):
    mo.md(r"""
    ## Why the last reader matters

    Donation is a promise about a particular version. If the old photo has
    another reader, finishing Preview still does not make the buffer free.
    The compiler must show that **every** other reader of the donated
    version finishes before the destructive write. For an asynchronous
    transfer that means waiting until the transfer has consumed the data.
    """)


@app.cell
def _(page):
    page.read(r"""
    Compare this last read with the [last write that supplied
    it](06_dependences.py). These mark opposite ends of a value’s life.
    """)


@app.cell
def _(check, mo):
    expected = "Overwrite in place" if check.safe else "Write to another buffer"
    answer = mo.ui.radio(
        ["Overwrite in place", "Write to another buffer"],
        label="Keeping this order, what is the least storage Tint can use safely?",
    )
    mo.as_html(answer)
    return answer, expected


@app.cell
def _(answer, expected, page):
    page.feedback(
        answer.value,
        expected,
        "Preview must finish before Tint writes. Another buffer preserves the old version.",
        "At the instant Tint writes, does anyone still need the untinted pixels?",
    )


if __name__ == "__main__":
    app.run()
