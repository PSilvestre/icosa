import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import figures as f
    import icosa as ic
    import marimo as mo
    from classroom import Lesson
    from diagrams import trace

    page = Lesson(36)
    return f, ic, mo, page, trace


@app.cell
def _(page):
    page.intro(r"""
    A compiler hands us timestamps instead of a schedule it built itself.
    W[i] writes at 3i. R[i] reads at 3i + 4. Every read follows its own
    write. Can two consecutive writes share a physical cell?

    ## Check two separate promises

    The flow rule W[i] → R[i] protects logical production. A layout
    adds a second obligation. All users of a value must finish before
    the cell is overwritten. Try mapping every write to one cell and
    then use two. The last row shows when a later write reuses each cell.
    """)


@app.cell
def _(mo):
    control = mo.ui.slider(
        1, 4, step=1, value=1, show_value=True, label="Physical cells"
    )
    mo.as_html(control)
    return (control,)


@app.cell
def _(control, f, ic, mo, trace):
    _k = control.value
    _w = ic.Set("{W[i]:0<=i<4}")
    _reads = ic.Relation("{R[i]->W[i]:0<=i<4}")
    _cells = ic.Relation(f"{{W[i]->M[i%{_k}]:0<=i<4}}")
    _clock = ic.Relation("{ W[i]->[3i]; R[i]->[3i+4] }").restrict(_w | _reads.domain())
    ic.Problem(_clock.domain(), _reads.T).check(_clock)
    _proof = ic.Times(_clock).check_reuse(ic.Reuse(_w, _cells, _reads))
    result = _proof.safe
    assert result == (_k >= 2)
    _next = [3 * (i + _k) if i + _k < 4 else None for i in range(4)]
    _witness = _proof.witness
    _msg = "Every reader finishes before the next write to its cell."
    if not result:
        _msg = f"The required pair {_witness.before} before {_witness.after} fails. Its order is {_witness.reason}."
    mo.vstack(
        [
            trace(
                "Times for each version",
                range(4),
                [
                    ("Write", [3 * i for i in range(4)]),
                    ("Read", [3 * i + 4 for i in range(4)]),
                    ("Overwrite", _next),
                ],
                errors={
                    (2, i)
                    for i, t in enumerate(_next)
                    if t is not None and t <= 3 * i + 4
                },
            ),
            mo.md(f"""
    **{_proof.status}** · {_msg}

    The next write to the same cell is 3k ticks later, with k physical
    cells. A read needs four ticks, so the strict test is 3k > 4 whenever
    the cell is reused. `Times.check_reuse` checks the supplied layout.
    Its conclusion depends on listing every read and alias.
    """),
            f.inspect_plot(_cells.plot()),
        ]
    )
    return (result,)


@app.cell
def _(page):
    page.read(r"""
    Compare the layout with the [live ranges of decoded
    photographs](18_memory.py). Sharing a cell is safe only once every
    required reader of the old value is done.
    """)


@app.cell
def _(mo, result):
    answer = mo.ui.radio(["Yes", "No"], label="Can this layout preserve every read?")
    expected = "Yes" if result else "No"
    mo.as_html(answer)
    return answer, expected


@app.cell
def _(answer, expected, page):
    page.feedback(
        answer.value,
        expected,
        "Two cells give a gap of six ticks. The old value survives for the four ticks it needs.",
        "Compare the overwrite time with the read time in the same column.",
    )


if __name__ == "__main__":
    app.run()
