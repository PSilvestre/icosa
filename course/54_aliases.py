import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import figures as f
    import icosa as ic
    import marimo as mo
    from classroom import Lesson

    page = Lesson(54)
    return f, ic, mo, page


@app.cell
def _(page):
    page.intro(r"""
    Each pixel contains a red byte and a green byte. A first operation writes the
    red field. A later one reads a byte through a second view. Do the two
    operations conflict?

    ## Translate names into common coordinates

    An **alias** occurs when two expressions can name the same storage. A compiler
    cannot infer physical separation from different variable names. Describe a
    field by the pair (record index, field number). A packed array of records maps
    that pair to byte 2i + field.

    Move the second view by zero, one or two bytes. It reads every second byte
    starting at that offset. Both views use a backing allocation of at least nine
    bytes. Match writers to readers by equal addresses. Which reader sees the
    first write?
    """)


@app.cell
def _(mo):
    control = mo.ui.slider(
        0,
        2,
        step=1,
        value=2,
        show_value=True,
        label="Offset of the second view in bytes",
    )
    mo.as_html(control)
    return (control,)


@app.cell
def _(control, ic, mo):
    d = control.value
    red = ic.Relation("{ W[i]->Field[i,0]:0<=i<4 }")
    packed = ic.Relation("{ Field[i,f]->Byte[2i+f]:0<=f<=1 }")
    writes = red.then(packed)
    reads = ic.Relation(f"{{ R[i]->Byte[2i+{d}]:0<=i<4 }}")
    shared = writes.then(reads.T)
    assert len(shared.pairs()) == [4, 0, 3][d]
    mo.show_code()
    return reads, writes


@app.cell
def _(f, reads, writes):
    _w = {x: i for (_, [i]), (_, [x]) in writes.pairs()}
    _r = {x: i for (_, [i]), (_, [x]) in reads.pairs()}
    _common = set(_w) & set(_r)
    _rows = ""
    for _name, _ops in (("W", _w), ("R", _r)):
        _rows += f.row(
            f.th(_name)
            + "".join(
                f.td(_ops.get(x, ""), "done focus" if x in _common else "")
                for x in range(9)
            )
        )
    f.study(
        "Which accesses share a byte?",
        f.table("Writer and reader indices by byte", ["", *range(9)], _rows, "photo"),
        "Each column is a physical byte. The two rows give the indices of its writer "
        "and reader. Boxes mark a shared byte.",
        f"{len(_common)} shared bytes. R[3] reads byte {max(_r)}.",
    )


@app.cell
def _(mo):
    mo.md(r"""
    ## Equal addresses are only the first test

    At offset two, R[0] reads the byte written by W[1]. W[0] has no reader in this
    view. The highlighted columns show conflicts. To find the actual value at a
    read we still need the original order and any intervening stores.

    If the offset is unknown but limited to these three choices, a conservative
    model can union their potential accesses. It may add conflicts. Assuming the
    views never overlap would instead miss real conflicts. A runtime guard can
    separate common cases.

    A **data-layout transformation** changes the address map. Storing all red
    bytes first and then all green bytes gives byte 4f + i for four records. Every
    user of a field must follow that change. An external view expecting the old
    layout may need a conversion.
    """)


@app.cell
def _(page):
    page.read(r"""
    Track [the writer that reaches a read](06_dependences.py) or [check whether a
    layout reuses a byte too early](36_storage.py).
    """)


@app.cell
def _(mo):
    answer = mo.ui.radio(
        ["Different names", "Different parity"],
        label="At offset one, why do the two views miss each other?",
    )
    expected = "Different parity"
    mo.as_html(answer)
    return answer, expected


@app.cell
def _(answer, expected, page):
    page.feedback(
        answer.value,
        expected,
        "Every red address is even. Each address in this read view is odd.",
        "Consider the residue modulo two.",
    )


if __name__ == "__main__":
    app.run()
