import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import figures as f
    import icosa as ic
    import marimo as mo
    from classroom import Lesson

    page = Lesson(71)
    return f, ic, mo, page


@app.cell
def _(page):
    page.intro(r"""
    Four workers produce one cell each. Four consumers each sum the entire row.
    Compare a consumer that reads only its matching cell. How many
    producer-to-consumer edges does each pattern require?

    ## Trace values through an entire interval

    W[i] writes X[i] exactly once. R[j] reads all four cells after the writes
    finish. X[2] therefore supplies R[0], R[1], R[2] and R[3]. Repeat this
    argument for each writer.

    Read the matrix one column at a time. A mark identifies a writer supplying
    that reader. Follow the boxed column to see how many writers supply
    R[1]. How many would remain if it read only its matching cell?
    """)


@app.cell
def _(mo):
    control = mo.ui.slider(
        2, 7, step=1, value=4, show_value=True, label="Writers and readers"
    )
    mo.as_html(control)
    return (control,)


@app.cell
def _(control, ic, mo):
    n = control.value
    cells = ic.Set(f"{{X[i]:0<=i<{n}}}")
    writers = ic.Set(f"{{W[i]:0<=i<{n}}}")
    readers = ic.Set(f"{{R[j]:0<=j<{n}}}")
    clock = ic.Relation("{W[i]->[0,i]; R[j]->[1,j]}").restrict(writers | readers)
    stores = ic.Relation("{W[i]->X[i]}").restrict(writers)
    loads = readers.product(cells)
    access = ic.Accesses(must_writes=stores, reads=loads)
    facts = access.analyze(clock.domain(), ic.Times(clock))
    flow = facts.raw
    assert flow == writers.product(readers)
    assert (cells - stores.range()).is_empty()
    assert flow.wrap().count() == n * n
    mo.show_code()
    return flow, n


@app.cell
def _(f, flow, n):
    _links = {(i, j) for (_, [i]), (_, [j]) in flow.pairs()}
    _rows = ""
    for _i in range(n):
        _row = f.th(f"W{_i}")
        for _j in range(n):
            _mark = "◆" if _i == _j else "●"
            _row += f.td(
                _mark if (_i, _j) in _links else "", "done focus" if _j == 1 else ""
            )
        _rows += f.row(_row)
    f.study(
        "Which writers supply R[1]?",
        f.table("Writers by reader", ["", *(f"R{j}" for j in range(n))], _rows),
        f"Both ● and ◆ are flow pairs. The {n} diamonds mark matching indices.",
        f"R[1] needs all {n} writers. The whole matrix contains {len(_links)} pairs.",
    )


@app.cell
def _(mo):
    mo.md(r"""
    ## Separate the size of the answer from the work of finding it

    The full matrix has N² pairs. Reading only matching cells would retain the N
    diagonal pairs. A short symbolic formula can describe the entire rectangle.
    Printing all its pairs still takes at least one operation per pair.

    To find missing definitions we can subtract written cells from required cells.
    When separate pieces cover consecutive integer values under the same
    conditions, Icosa can combine them into one interval before subtraction. This
    reduces intermediate work without changing a single edge.

    A gap or a different guard can invalidate that shortcut. Even with this
    improvement large dense flows can exhaust a budget. A timeout says nothing
    about whether a particular value has a writer.
    """)


@app.cell
def _(f, ic):
    _row = ic.Set("{X[i]:0<=i<7}")
    _written = ic.Set("{X[i]:0<=i<3; X[i]:4<=i<7}")
    _missing = _row - _written
    assert _missing == ic.Set("{X[3]}")
    _holes = {i for _, [i] in _missing.points()}
    _cells = "".join(
        f.td("×", "bad focus") if i in _holes else f.td("✓", "done") for i in range(7)
    )
    f.study(
        "What if the writers leave a gap?",
        f.table("Seven required cells", list(range(7)), f.row(_cells)),
        "In this separate row of seven cells, ✓ marks a definite store. "
        "The reader requires all seven cells.",
        "× X[3] must come from the caller. Taking the hull of the stores "
        "would fill this gap and hide the missing input.",
        problem=True,
    )


@app.cell
def _(page):
    page.read(r"""
    Compare [the last writer of one cell](06_dependences.py) with [a value
    supplied at entry](58_boundary.py).
    """)


@app.cell
def _(mo):
    answer = mo.ui.radio(
        ["One", "Four", "Nine"],
        label="If the reader count stays fixed at four, how many new pairs does a fifth writer add?",
    )
    expected = "Four"
    mo.as_html(answer)
    return answer, expected


@app.cell
def _(answer, expected, page):
    page.feedback(
        answer.value,
        expected,
        "The fifth cell supplies each of four readers.",
        "Count one new row of the matrix.",
    )


if __name__ == "__main__":
    app.run()
