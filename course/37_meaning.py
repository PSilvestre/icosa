import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import figures as f
    import icosa as ic
    import marimo as mo
    from classroom import Lesson

    page = Lesson(37)
    return f, ic, mo, page


@app.cell
def _(page):
    page.intro(r"""
    Two machines brighten a row of pixels. One scans left to right, the other
    right to left. If every output uses only its own original pixel, both machines
    agree. Now let each position copy its left neighbour **in the same array**.

    ## A trace is an experiment

    Start with the values 1, 2, 3, 4. In increasing order the first copy puts 1
    into position 1. The next copy reads that new 1. In decreasing order the first
    copy reads 3 before anything can overwrite it. Predict the two final rows.

    A **transformation** changes how the program runs. It is legal for a specified
    set of inputs if it preserves all observable results on those inputs. Here the
    observer reads the entire final row. Use the switch to change the program so
    every read comes from a separate snapshot.
    """)


@app.cell
def _(mo):
    control = mo.ui.checkbox(value=False, label="Read a saved copy of the input")
    mo.as_html(control)
    return (control,)


@app.cell
def _(control, ic, mo):
    saved = control.value
    work = ic.Set("{ Copy[i] : 1<=i<4 }")
    indices = sorted(i for _, [i] in work.points())

    def scan(values, order):
        row = list(enumerate(values))
        source = row.copy() if saved else row
        history = [(None, row.copy())]
        for i in order:
            row[i] = source[i - 1]
            history.append((i, row.copy()))
        return [v for _, v in row], history

    up, forward = scan([1, 2, 3, 4], indices)
    down, backward = scan([1, 2, 3, 4], reversed(indices))
    assert (up == down) == saved
    mo.show_code()
    return backward, down, forward, indices, scan, up


@app.cell
def _(backward, down, f, forward, indices, scan, up):
    def _trace(title, history):
        _rows = []
        for written, row in history:
            cells = f.th("Start" if written is None else f"Write {written}")
            for j, (origin, value) in enumerate(row):
                style = "done" if origin == 2 else ""
                if written == j:
                    style += " focus"
                if origin == 3:
                    style = "bad"
                cells += f.td(value, style)
            _rows.append(f.row(cells))
        return f.panel(
            title, f.table(title, ["", *range(4)], "".join(_rows), "pipeline")
        )

    _row = [3, 3, 3, 7]
    _up, _a = scan(_row, indices)
    _down, _b = scan(_row, reversed(indices))
    assert _up == _down == [3] * 4
    f.study(
        "Where does the original value at position 2 go?",
        f.pair(_trace("Increasing", forward), _trace("Decreasing", backward))
        + f.key(("Original 3", "done"), ("New write", "focus"), ("Never read", "bad"))
        + f"<p>Final rows · {up} and {down}.</p>"
        + "<p><b>Now try [3,3,3,7].</b> Follow the same position again. "
        "Only one of these threes came from position 2.</p>"
        + f.pair(_trace("Increasing", _a), _trace("Decreasing", _b)),
        "The box at position 3 marks the overwrite of 7. It happens last in the "
        "increasing scan and first in the decreasing scan. Neither scan reads the 7.",
        f"Both scans return {_up} on this input. Equal values can hide a change of source.",
    )


@app.cell
def _(mo):
    mo.md(r"""
    ## From one disagreement to a general rule

    A single disagreement disproves legality. Agreement on one input is weaker.
    With four equal pixels even the in-place versions agree.

    For a proof, name the copy to position i as Copy[i]. For every i from 1 to 2,
    Copy[i+1] needs the value just written by Copy[i] in the original in-place
    loop. These two arrows force the increasing order. With a snapshot, no copy
    writes a location read by another. Each writes a different destination, so
    every permutation gives the same row for **any** input.

    A polyhedral compiler records visits, accesses and order separately. This
    separation lets us change one and ask which promises the others still need.
    """)


@app.cell
def _(page):
    page.read(r"""
    Follow a value through [its last writer](06_dependences.py) or learn to
    describe the two arrays as [different tuple spaces](38_spaces.py).
    """)


@app.cell
def _(mo):
    answer = mo.ui.radio(
        ["Yes", "No"],
        label="Would identical output on an all-zero row prove reversal safe?",
    )
    expected = "No"
    mo.as_html(answer)
    return answer, expected


@app.cell
def _(answer, expected, page):
    page.feedback(
        answer.value,
        expected,
        "Every copy would write zero. The initial row hides the dependence.",
        "Try replacing one zero by 7.",
    )


if __name__ == "__main__":
    app.run()
