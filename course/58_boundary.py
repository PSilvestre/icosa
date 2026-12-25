import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import diagrams
    import figures
    import icosa as ic
    import marimo as mo
    from classroom import Lesson

    page = Lesson(58)
    return diagrams, figures, ic, mo, page


@app.cell
def _(page):
    page.intro(r"""
    A function reads X, writes a temporary result there, then replaces it with a
    final result. Can the caller observe the temporary? Can we omit the input
    transfer or the final copy back?

    ## Look through the caller’s eyes

    A **live-in** access reads a value from before the region. A **live-out**
    write can supply a value visible after the region. Specify which locations are
    available at entry and which locations the caller observes at exit.

    R reads first. A and B then write the same cell in that order. No internal
    read follows A. Turn on the caller’s observation. Which writer now matters?
    """)


@app.cell
def _(mo):
    control = mo.ui.checkbox(value=False, label="Caller observes X at exit")
    mo.as_html(control)
    return (control,)


@app.cell
def _(control, ic, mo):
    observe = control.value
    t = ic.Relation("{R[]->[0];A[]->[1];B[]->[2]}")
    x = ic.Set("{X[0]}")
    a = ic.Accesses(
        reads=ic.Relation("{R[]->X[0]}"),
        must_writes=ic.Relation("{A[]->X[0];B[]->X[0]}"),
        entry=x,
        exit=x if observe else ic.Set("{}"),
    )
    f = a.analyze(t.domain(), ic.Times(t))
    assert f.live_in == ic.Relation("{R[]->X[0]}")
    assert f.live_out == ic.Relation("{B[]->X[0]}" if observe else "{}")
    mo.show_code()
    return (f,)


@app.cell
def _(diagrams, f):
    _out = not f.live_out.is_empty()
    diagrams.trace(
        "Definition visible at each boundary",
        ["Entry", "R", "A", "B", "Exit"],
        [("Version", ["input", "input", "a", "b", "b" if _out else None])],
        focus={(0, 0), (0, 1)} | ({(0, 3), (0, 4)} if _out else set()),
    )


@app.cell
def _(mo):
    mo.md(r"""
    ## Derive the exit set

    Start with writes to observable locations. Remove each write followed by a
    definite overwrite or a kill before exit. With X observable, B survives
    because nothing overwrites it. A does not survive. If B were optional, A could
    supply the final version on the path where B skips its store.

    Now let the caller observe four cells. A writes all four, then B
    overwrites just the even cells. Follow the surviving A writes across
    the boundary.
    """)


@app.cell
def _(figures, ic):
    _clock = ic.Relation("{A[i]->[0,i]:0<=i<4; B[i]->[1,i]:i=0 or i=2}")
    _writes = ic.Relation("{A[i]->X[i]:0<=i<4; B[i]->X[i]:i=0 or i=2}")
    _cells = ic.Set("{X[i]:0<=i<4}")
    _access = ic.Accesses(must_writes=_writes, exit=_cells)
    _visible = _access.analyze(_clock.domain(), ic.Times(_clock)).live_out
    assert _visible == ic.Relation("{A[i]->X[i]:i=1 or i=3; B[i]->X[i]:i=0 or i=2}")
    _last = {i: name for (name, _), (_, [i]) in _visible.pairs()}
    _stores = {(name, i) for (name, _), (_, [i]) in _writes.pairs()}
    _rows = ""
    for _i in range(4):
        _line = figures.th(f"X[{_i}]")
        for _writer in ("A", "B"):
            if (_writer, _i) in _stores:
                _wins = _last[_i] == _writer
                _line += figures.td(f"{_writer}[{_i}]", "done focus" if _wins else "")
            else:
                _line += figures.td("—", "off")
        _line += figures.td(f"→ {_last[_i]}[{_i}]", "done")
        _rows += figures.row(_line)
    figures.study(
        "Who supplies each output?",
        figures.table(
            "Final writer per cell", ["Cell", "First", "Later", "Exit"], _rows
        ),
        "The boxed store supplies the caller. A dash means no later write to this cell.",
        "A[1] and A[3] survive. The later writes touch other cells.",
    )


@app.cell
def _(mo):
    mo.md(r"""
    An entry declaration supplies a value when needed. It cannot force every read
    to use that value. A local write before R could replace it. Likewise an exit
    declaration identifies a location, not the particular statement that must
    supply it.

    A write that never reaches a read or a visible output is a candidate for
    removal. Check other effects of its statement before deleting the entire
    operation.
    """)


@app.cell
def _(page):
    page.read(r"""
    Use [possible last writers](56_optional.py) to handle conditionals, then work
    backwards from [demanded outputs](16_demand.py).
    """)


@app.cell
def _(mo):
    answer = mo.ui.radio(
        ["Yes", "No"],
        label="When the caller observes X, can A still supply it after a definite B?",
    )
    expected = "No"
    mo.as_html(answer)
    return answer, expected


@app.cell
def _(answer, expected, page):
    page.feedback(
        answer.value,
        expected,
        "B definitely replaces A before exit.",
        "Start at exit and walk backwards.",
    )


if __name__ == "__main__":
    app.run()
