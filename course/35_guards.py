import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import figures as f
    import icosa as ic
    import marimo as mo
    from classroom import Lesson

    page = Lesson(35)
    return f, ic, mo, page


@app.cell
def _(page):
    page.intro(r"""
    A sensor may produce up to six samples. At run time a length L
    becomes known. Only indices below L execute. Each active sample tests
    a predicate, then either keeps or replaces a pixel.

    ## Separate decisions from their consequences

    Use even indices for the true branch in this trace. The real predicate
    could depend on data. Its result has to be available before either
    branch can decide to run. Pairing operations with the **same**
    predicate key lets us rule out impossible combinations.
    Move the length to zero and watch which obligations disappear.
    """)


@app.cell
def _(mo):
    control = mo.ui.slider(
        0, 6, step=1, value=4, show_value=True, label="Runtime length L"
    )
    mo.as_html(control)
    return (control,)


@app.cell
def _(control, f, ic, mo):
    result = control.value
    _active = ic.Set("[L]->{ Sample[i]:0<=i<6 and i<L }").bind(L=result)
    _true = ic.Relation("{Keep[i]->Flag[i]:0<=i<6}")
    _false = ic.Relation("{Replace[i]->Flag[i]:0<=i<6}")
    _exclusive = _true.then(_false.T)
    assert len(_exclusive.pairs()) == 6
    _calls = ic.Relation(
        "{Sample[i]->Keep[i]:i%2=0;Sample[i]->Replace[i]:i%2=1}"
    ).image(_active)
    _reads = (_true | _false).restrict(_calls)
    assert _reads.range().count() == result
    _work = _calls | _reads.range()
    _clock = ic.Relation("{Flag[i]->[i,0];Keep[i]->[i,1];Replace[i]->[i,1]}").restrict(
        _work
    )
    ic.Problem(_work, _reads.T).check(_clock)
    _names = {i: name for name, [i] in _calls.points()}
    _flags = {i for _, [i] in _reads.range().points()}
    _rows = ""
    for _i in range(6):
        _row = f.th(f"i = {_i}")
        if _i in _flags:
            _row += f.td("Read") + f.td(_names[_i], "done")
        else:
            _row += f.td("Skipped", "off") + f.td("Skipped", "off")
        _rows += f.row(_row)
    mo.vstack(
        [
            f.study(
                f"Which samples run at L = {result}?",
                f.table(
                    "Potential and executed work", ["Sample", "Flag", "Body"], _rows
                ),
                f"Predicate reads · {len(_flags)} &nbsp; Active samples · {result} "
                f"&nbsp; Skipped samples · {6 - result}",
            ),
            mo.md("""
    `keep.then(replace.T)` matches opposite outcomes for the same key.
    Keep[0] excludes Replace[0]. It says nothing about Replace[1].
    A clock of [i,0] for publishing and [i,1] for the chosen operation
    puts each decision after its flag. This checks the selected execution.
    The model assumes L is available before the loop and the caller has
    identified opposite predicates correctly.
    """),
        ]
    )
    return (result,)


@app.cell
def _(page):
    page.read(r"""
    The decision itself has a producer and consumers. Apply the [usual last-
    writer test](06_dependences.py) to the flag as well as to the pixels.
    """)


@app.cell
def _(mo, result):
    answer = mo.ui.radio(
        ["0", "1", "2", "3", "4", "5", "6"],
        label="How many flags does this execution need?",
    )
    expected = str(result)
    mo.as_html(answer)
    return answer, expected


@app.cell
def _(answer, expected, page):
    page.feedback(
        answer.value,
        expected,
        "Each active operation tests exactly one flag, regardless of which branch wins.",
        "Count the active indices, including the ones taking the false branch.",
    )


if __name__ == "__main__":
    app.run()
