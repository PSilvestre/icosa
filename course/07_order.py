import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import figures
    import icosa as ic
    import marimo as mo
    from classroom import Lesson

    page = Lesson(7)
    return figures, ic, mo, page


@app.cell
def _(page):
    page.intro(
        """
    `First[]` stores 10 in `X[0]`. Then `Read[]` copies that value.
    Finally `Last[]` stores 20, either over the 10 or in a spare slot.
    Keep the read result and the final contents of all written slots.
    What could go wrong if we ran `Last[]` early?
    """,
    )


@app.cell
def _(mo):
    mo.md(r"""
    ## Try a swap on paper

    The proposed transformation moves the last store across the read.
    Imagine keeping the old value in a spare slot. Which ordering rules
    would still be necessary?

    ```python
    X[0] = 10
    snapshot = X[0]
    X[slot] = 20
    ```

    Compare the two traces. A red value means the swap changed the
    snapshot. Changing the slot is a storage decision that can make an
    otherwise unsafe reordering possible.
    """)


@app.cell
def _(mo):
    control = mo.ui.checkbox(value=False, label="Give Last a separate slot X[1]")
    mo.as_html(control)
    return (control,)


@app.cell
def _(slot):
    from diagrams import trace as _trace

    _trace(
        "Snapshot under two execution orders",
        ["1", "2", "3", "Result"],
        [
            ("Original", ["W 10", "Read", "W 20", 10]),
            ("Swapped", ["W 10", "W 20", "Read", 10 if slot else 20]),
        ],
        errors=set() if slot else {(1, 3)},
        focus={(1, 3)} if slot else set(),
    )


@app.cell
def _(mo):
    mo.md("""
    We give the three operations times 0, 1 and 2. The `exit` set tells
    Icosa which locations we will inspect after the program finishes.
    Look for three kinds of order constraints.

    | Dependence | What the order protects |
    |---|---|
    | Flow (RAW) | Read after write so the reader gets its input. |
    | Anti (WAR) | Write after read so the next write cannot erase that input too soon. |
    | Output (WAW) | Write after write so the intended value survives. |
    """)


@app.cell
def _(control, ic, mo):
    slot = int(control.value)
    order = ic.Relation("{ First[] -> [0]; Read[] -> [1]; Last[] -> [2] }")
    writes = ic.Relation(f"{{ First[] -> X[0]; Last[] -> X[{slot}] }}")
    access = ic.Accesses(
        must_writes=writes,
        reads=ic.Relation("{ Read[] -> X[0] }"),
        exit=writes.range(),
    )
    facts = access.analyze(order.domain(), ic.Times(order))
    mo.show_code()
    return facts, slot


@app.cell
def _(facts, mo, slot):
    assert facts.raw.pairs() == [(("First", []), ("Read", []))]
    assert facts.war.pairs() == ([(("Read", []), ("Last", []))] if slot == 0 else [])
    assert facts.waw.pairs() == ([(("First", []), ("Last", []))] if slot == 0 else [])
    mo.md(f"""
    **Last writes X[{slot}].** The flow edge stays in both layouts.
    Give `Last[]` its own slot and follow the other two edges.
    Which of them disappear?
    """)


@app.cell
def _(facts, figures):
    _rows = ""
    for _kind, _relation in (
        ("Flow", facts.raw),
        ("Anti", facts.war),
        ("Output", facts.waw),
    ):
        _links = [f"{a} → {b}" for (a, _), (b, _) in _relation.pairs()]
        _rows += figures.row(
            figures.th(_kind)
            + figures.td(
                ", ".join(_links) if _links else "None", "done" if _links else "off"
            )
        )
    figures.study(
        "Which operations must stay in order?",
        figures.table(
            "Required order by dependence", ["Dependence", "Earlier → later"], _rows
        ),
    )


@app.cell
def _(facts, figures):
    figures.inspect_plot(facts.plot())


@app.cell
def _(mo):
    mo.md(r"""
    ## Which constraints come from storage?

    The reader needs the result of First in either layout. Sharing the slot
    introduces two more obligations. Read has to finish before Last destroys
    its input, and Last must remain the final writer of the observed slot.
    Giving Last its own destination removes both obligations when the program
    can use that destination for the new version. This is the idea behind
    renaming a temporary to expose parallel work.
    """)


@app.cell
def _(page):
    page.read(r"""
    Moving one value to a new slot can remove an ordering constraint. The
    reverse question arises when we [check a proposed buffer
    layout](36_storage.py).
    """)


@app.cell
def _(facts, mo):
    expected = "10" if facts.war.is_empty() else "20"
    answer = mo.ui.radio(
        ["10", "20"],
        label="With the current slots, what would Read see in the order First, Last, Read?",
    )
    mo.as_html(answer)
    return answer, expected


@app.cell
def _(answer, expected, page, slot):
    page.feedback(
        answer.value,
        expected,
        f"Last stores 20 in X[{slot}]. Only a write to X[0] changes the value Read sees.",
        "Track X[0] alone. After First stores 10, does Last overwrite that same slot?",
    )


if __name__ == "__main__":
    app.run()
