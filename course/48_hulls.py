import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import diagrams
    import figures as f
    import icosa as ic
    import marimo as mo
    from classroom import Lesson

    page = Lesson(48)
    return diagrams, f, ic, mo, page


@app.cell
def _(page):
    page.intro(r"""
    The first and last occupied slots are 0 and 6. Can a loop visit every position
    in between? A bounding interval says nothing about holes.

    ## Three different questions

    A **sample** gives one witness. A **scan** visits every valid point. A
    **convex hull** is the smallest convex region containing the points, so it
    includes the segment between any two of them. The integer points of that
    region can include positions absent from the original set.

    Keep a few evenly spaced slots. Dots are the real visits. Crosses are
    additional visits a scan of the hull would make without a guard. Change the
    stride to one.
    """)


@app.cell
def _(mo):
    control = mo.ui.slider(1, 3, step=1, value=2, show_value=True, label="Stride")
    mo.as_html(control)
    return (control,)


@app.cell
def _(control, ic, mo):
    s = control.value
    visits = ic.Set(f"{{X[i]:0<=i<=6 and i%{s}=0}}")
    witness = visits.sample()
    hull = visits.integer_hull()
    extra = hull - visits
    assert witness is not None
    assert visits <= hull
    assert extra.count() == 7 - visits.count()
    mo.show_code()
    return extra, visits, witness


@app.cell
def _(diagrams, extra, mo, visits, witness):
    _v = {i for _, [i] in visits.points()}
    _e = {i for _, [i] in extra.points()}
    mo.vstack(
        [
            diagrams.trace(
                "A scan of the hull fills every gap",
                range(7),
                [
                    ("Visits", ["●" if i in _v else None for i in range(7)]),
                    ("Hull", ["×" if i in _e else "●" for i in range(7)]),
                ],
                errors={(1, i) for i in _e},
            ),
            mo.md(
                f"One witness has index **{witness[0][1][0]}**. The hull adds **{len(_e)}** positions."
            ),
        ]
    )


@app.cell
def _(f, ic):
    _corners = ic.Set("{P[0,0];P[0,3];P[3,0]}")
    _box = ic.Set("{P[i,j]:0<=i<=3 and 0<=j<=3}")
    _triangle = _corners.integer_hull()
    _candidate = ic.Set("{P[3,3]}")
    assert _triangle == _box & ic.Set("{P[i,j]:i+j<=3}")
    assert _candidate <= _box and (_candidate & _triangle).is_empty()
    _inside = {tuple(p) for _, p in _triangle.points()}
    _observed = {tuple(p) for _, p in _corners.points()}
    _marks = [
        f.rect(49, 39, 183, 183, "#edf1ef", "#122f34", 1.8),
        '<path d="M49 39V222H232Z" fill="#d4ede3" stroke="#006552" stroke-width="2"/>',
        f.text(25, 16, "j ↑", "bold"),
        f.text(264, 246, "i →", "bold"),
        f.text(251, 44, "(3,3)", "warning", "start"),
    ]
    for _k in range(4):
        _marks.append(f.text(49 + 61 * _k, 246, _k))
        _marks.append(f.text(25, 227 - 61 * _k, _k))
    for _, [_i, _j] in _box.points():
        _x = 49 + 61 * _i
        _y = 222 - 61 * _j
        if _i == _j == 3:
            _marks.append(f.dot(_x, _y, 10, "white", "#a12c16", 2))
            _marks.append(f.text(_x, _y + 5, "×", "warning"))
        elif (_i, _j) in _inside:
            _marks.append(f.dot(_x, _y, 5))
            if (_i, _j) in _observed:
                _marks.append(f.dot(_x, _y, 10, "none", "#122f34", 2))
        else:
            _marks.append(f.dot(_x, _y, 4, "white", "#425e5e", 1.5))
    f.study(
        "Does the hull reach the fourth corner of the box?",
        f.svg(
            308, 256, "The square includes (3,3) outside the triangle", "".join(_marks)
        ),
        f"Rings mark the three observations. The triangular hull has {_triangle.count()} "
        f"filled points. The box has {_box.count()} points, including the open circles and ×.",
        "All three observations satisfy i + j ≤ 3. So does every point in their hull. "
        "At (3,3), the sum is 6. The box admits it because it bounds each coordinate separately.",
    )


@app.cell
def _(mo):
    mo.md(r"""
    ## Check which direction is safe

    Suppose we reserve enough space for every position in the hull. The extra
    slots may waste memory, but every actual position fits. Executing a store at
    an extra position is different. It might overwrite a neighbour's value. A scan
    can still use the hull for its bounds if it also tests membership in the
    original set.

    One witness is enough to disprove emptiness. No fixed finite set of samples
    can establish an unbounded universal statement without an additional argument.
    A symbolic inclusion check is one way to supply that argument.

    When a hull is formed with free parameters, those parameters can be
    coordinates of the hull too. Bind the input first if the question concerns one
    particular run.
    """)


@app.cell
def _(page):
    page.read(r"""
    See [why a conservative cover can preserve a computation](17_precision.py) and
    [how a C loop can miss a hole](24_c.py).
    See which equalities remain in [the affine hull](66_affine.py).
    """)


@app.cell
def _(mo):
    answer = mo.ui.radio(
        ["Yes", "No"], label="Can a hull add an integer point between two real visits?"
    )
    expected = "Yes"
    mo.as_html(answer)
    return answer, expected


@app.cell
def _(answer, expected, page):
    page.feedback(
        answer.value,
        expected,
        "The segment between 0 and 2 contains 1.",
        "Use stride two.",
    )


if __name__ == "__main__":
    app.run()
