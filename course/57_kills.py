import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import diagrams
    import icosa as ic
    import marimo as mo
    from classroom import Lesson

    page = Lesson(57)
    return diagrams, ic, mo, page


@app.cell
def _(page):
    page.intro(r"""
    A scratch buffer holds a decoded image. The program releases it and later
    reads from the same address. Looking backwards for the nearest write finds the
    decode. Is that a valid source?

    ## A kill ends a lifetime

    A **kill** invalidates a location without supplying a new value. It models the
    end of a value’s lifetime even on a machine that leaves every bit in place. A
    later write can create a new value there.

    Compare three runs. At 0 neither middle event touches X. At 1 we erase it. At
    2 we erase it and then write a replacement. Predict what the final read sees
    in each run.
    """)


@app.cell
def _(mo):
    control = mo.ui.slider(
        0, 2, step=1, value=1, show_value=True, label="0 keep · 1 erase · 2 refill"
    )
    mo.as_html(control)
    return (control,)


@app.cell
def _(control, ic, mo):
    mode = control.value
    t = ic.Relation("{Init[]->[0];Erase[]->[1];New[]->[2];Read[]->[3]}")
    writes = ic.Relation("{Init[]->X[0]}")
    if mode == 2:
        writes = writes | ic.Relation("{New[]->X[0]}")
    a = ic.Accesses(
        must_writes=writes,
        reads=ic.Relation("{Read[]->X[0]}"),
        kills=ic.Relation("{Erase[]->X[0]}") if mode else None,
    )
    f = a.analyze(t.domain(), ic.Times(t))
    sources = [p[0] for p, _ in f.raw.pairs()]
    invalid = not f.killed.is_empty()
    assert sources == [["Init"], [], ["New"]][mode]
    assert invalid == (mode == 1)
    mo.show_code()
    return mode, sources


@app.cell
def _(diagrams, mode, sources):
    _life = [
        "old",
        "×" if mode else "old",
        ["old", "×", "new"][mode],
        sources[0] if sources else "invalid",
    ]
    diagrams.trace(
        "× means no live value. Read gives the reader’s source.",
        ["Init", "Erase", "New", "Read"],
        [("X", _life)],
        errors={(0, i) for i, x in enumerate(_life) if x in ("×", "invalid")},
    )


@app.cell
def _(mo):
    mo.md(r"""
    ## Why the first write cannot rescue the read

    Between Init and Read a kill cancels the definition. Moving Init later to make
    the read succeed would change the program. Declaring the cell initialized at
    entry also cannot help, because that definition ends at the same kill.

    When New writes a replacement, the read can be valid again. It sees the new
    version. This still fails a specification that requires the old picture.
    Distinguish the question “is a value defined?” from “is this the value the
    algorithm needs?”

    An incoming read with no earlier local write may be a valid input. A killed
    read needs a fresh definition or a different lifetime. Icosa reports these
    facts separately.
    """)


@app.cell
def _(page):
    page.read(r"""
    Relate this to [donating storage after the last read](19_reuse.py) and [inputs
    at a region boundary](58_boundary.py).
    """)


@app.cell
def _(mo):
    answer = mo.ui.radio(
        ["Yes", "No"], label="Can an earlier initialization survive a later kill?"
    )
    expected = "No"
    mo.as_html(answer)
    return answer, expected


@app.cell
def _(answer, expected, page):
    page.feedback(
        answer.value,
        expected,
        "The kill ends all earlier definitions of that location.",
        "Which event creates the next valid value?",
    )


if __name__ == "__main__":
    app.run()
