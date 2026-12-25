import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import figures as f
    import icosa as ic
    import marimo as mo
    from classroom import Lesson

    page = Lesson(38)
    return f, ic, mo, page


@app.cell
def _(page):
    page.intro(r"""
    A camera labels its pixels X[0] to X[5]. A filter creates Y[0] to Y[5]. Does
    writing Y[2] overwrite X[2]? The answer depends on the storage model. For now
    give them distinct arrays.

    ## Read the braces

    A **tuple** is an ordered list of coordinates with a name. The name and the
    number of coordinates identify a **space** here. X[2] and Y[2] are different
    points, as are X[2] and X[2,0]. A set records membership, so adding a point
    twice leaves one copy.

    Let crop A contain the first three X pixels. Let B start at a chosen
    position and extend to the end. Set its start to 4, then rename B’s
    pixels from X to Y. Which X pixels do the two crops leave uncovered?
    """)


@app.cell
def _(mo):
    control = mo.ui.slider(
        0, 6, step=1, value=4, show_value=True, label="First index in B"
    )
    mo.as_html(control)
    return (control,)


@app.cell
def _(mo):
    rename = mo.ui.checkbox(value=False, label="Take crop B from Y")
    mo.as_html(rename)
    return (rename,)


@app.cell
def _(control, ic, mo, rename):
    k = control.value
    camera = ic.Set("{ X[i] : 0<=i<6 }")
    a = ic.Set("{ X[i] : 0<=i<3 }")
    name = "Y" if rename.value else "X"
    b = ic.Set(f"{{ {name}[i] : {k}<=i<6 }}")
    both = a & b
    either = a | b
    left = a - b
    gap = camera - either
    assert gap.count() == (3 if rename.value else max(0, k - 3))
    assert left | both == a
    assert (a <= b) == left.is_empty()
    assert (a & ic.Set("{ Y[0] }")).is_empty()
    mo.show_code()
    return a, b, both, either, gap, left


@app.cell
def _(a, b, both, either, f, gap, left):
    _rows = []
    for _label, _set in [
        ("A", a),
        ("B", b),
        ("Both", both),
        ("Either", either),
        ("A only", left),
        ("Gap in X", gap),
    ]:
        _cells = [[] for _ in range(6)]
        for _name, [_i] in sorted(_set.points()):
            _cells[_i].append(f"{_name}[{_i}]")
        _style = "bad" if _label == "Gap in X" else "done"
        _rows.append(
            f.row(
                f.th(_label)
                + "".join(
                    f.td("<br>".join(cell), _style if cell else "idle")
                    for cell in _cells
                )
            )
        )
    f.study(
        "Which points are in each crop?",
        f.table(
            "Membership by tuple name and index",
            ["", *range(6)],
            "".join(_rows),
            "pipeline",
        ),
        f"Uncovered X pixels · <b>{gap.count()}</b>. An empty cell means no point at that index.",
        "Starting B at 4 in X leaves only X[3] uncovered. Switching B to Y "
        "leaves three gaps in X because Y[4] and Y[5] cover neither X[4] nor X[5].",
    )


@app.cell
def _(mo):
    mo.md(r"""
    ## Prove inclusion by looking for a missing point

    For any point p, membership in the **intersection** requires both tests.
    Membership in the **union** requires at least one. The **difference** A − B
    keeps precisely those points passing the first test and failing the second.

    If A − B is empty, every member of A belongs to B. We write $A \subseteq B$.
    The converse also holds. This turns a statement about every point into an
    emptiness test. Equality requires inclusion in **both** directions.
    Disjointness instead asks whether the intersection is empty.

    With B in X and k = 3 the sets are disjoint but their union still covers
    the row. A complement always needs a universe. Here it is the six camera
    pixels in X.
    """)


@app.cell
def _(page):
    page.read(r"""
    See [what happens when two names share storage](54_aliases.py) and [how a set
    can have holes](02_strides.py).
    """)


@app.cell
def _(mo):
    answer = mo.ui.radio(
        ["A is a subset of B", "A and B are equal", "B is empty"],
        label="If A − B is empty, which statement follows?",
    )
    expected = "A is a subset of B"
    mo.as_html(answer)
    return answer, expected


@app.cell
def _(answer, expected, page):
    page.feedback(
        answer.value,
        expected,
        "B can still have extra members.",
        "Consider A = {0} and B = {0,1}.",
    )


if __name__ == "__main__":
    app.run()
