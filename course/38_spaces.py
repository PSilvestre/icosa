import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import icosa as ic
    import marimo as mo
    import diagrams
    from classroom import Lesson

    page = Lesson(38)
    return diagrams, ic, mo, page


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

    Let A contain the first four pixels. Let B start at a chosen position and
    extend to the end. In the diagram a dot means membership. Predict which row
    first becomes empty as B moves right.
    """)


@app.cell
def _(mo):
    control = mo.ui.slider(
        0, 6, step=1, value=2, show_value=True, label="First index in B"
    )
    mo.as_html(control)
    return (control,)


@app.cell
def _(control, ic, mo):
    k = control.value
    a = ic.Set("{ X[i] : 0<=i<4 }")
    b = ic.Set(f"{{ X[i] : {k}<=i<6 }}")
    both = a & b
    either = a | b
    left = a - b
    assert left | both == a
    assert (a <= b) == left.is_empty()
    assert (a & ic.Set("{ Y[0] }")).is_empty()
    mo.show_code()
    return a, b, both, either, left


@app.cell
def _(a, b, both, diagrams, either, left):
    _rows = []
    for _label, _set in [
        ("A", a),
        ("B", b),
        ("Both", both),
        ("Either", either),
        ("A only", left),
    ]:
        _xs = {i for _, [i] in _set.points()}
        _rows.append((_label, ["●" if i in _xs else None for i in range(6)]))
    diagrams.trace(
        "Membership by pixel index",
        range(6),
        _rows,
        focus={
            (r, i) for r, (_, row) in enumerate(_rows) for i, x in enumerate(row) if x
        },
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

    At k = 4 the sets are disjoint but their union still covers the row. At k = 5,
    X[4] belongs to neither. A complement always needs a universe. Here it is the
    six camera pixels.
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
