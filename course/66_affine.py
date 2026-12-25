import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import diagrams
    import icosa as ic
    import marimo as mo
    from classroom import Lesson

    page = Lesson(66)
    return diagrams, ic, mo, page


@app.cell
def _(page):
    page.intro(r"""
    A sensor recorded two locations, (1,3) and (3,7). One engineer wants a region
    between them. Another wants an equation that holds at both. Should their
    models include (4,9)?

    ## Draw the line before choosing its extent

    Moving two columns right raises the row by four. The slope is two.
    Substituting (1,3) gives the intercept one. The first model keeps the segment.
    The second keeps the whole line y = 2x + 1.

    An **affine hull** retains all affine equalities that hold at every point. It
    gives up inequalities such as x ≤ 3. Add a third point at (2,4). Which
    nontrivial equality could survive?
    """)


@app.cell
def _(mo):
    control = mo.ui.checkbox(value=False, label="Add an off-line observation")
    mo.as_html(control)
    return (control,)


@app.cell
def _(control, ic, mo):
    samples = ic.Set("{P[1,3]; P[3,7]}")
    if control.value:
        samples = samples | ic.Set("{P[2,4]}")
    affine = samples.affine_hull()
    convex = samples.integer_hull()
    window = ic.Set("{P[x,y]:0<=x<=4 and 0<=y<=9}")
    visible = affine & window
    expected_line = ic.Set("{P[x,2x+1]}")
    assert samples <= convex <= affine
    assert affine == (ic.Set("{P[x,y]}") if control.value else expected_line)
    mo.show_code()
    return samples, convex, visible


@app.cell
def _(convex, diagrams, mo, samples, visible):
    def _points(s):
        return {tuple(p) for _, p in s.points()}

    _observed = _points(samples)
    _segment = _points(convex)
    mo.vstack(
        [
            diagrams.lattice(
                "Rings mark observations. Dots form the integer hull. Crosses extend it to the affine hull.",
                range(5),
                range(10),
                _segment,
                axes=("x", "y"),
                ringed=_observed,
                removed=_points(visible) - _segment,
            ),
            mo.md(
                f"**{len(_observed)}** observations, **{len(_segment)}** integer hull points and **{visible.count()}** affine hull points in the window."
            ),
        ]
    )


@app.cell
def _(mo):
    mo.md(r"""
    ## A third point can destroy a line

    Before the extra observation, the integer points of the segment include (2,5).
    Even that middle point was never observed. The affine hull adds both (0,1) and
    (4,9) and continues outside the picture.

    After adding (2,4), a line through the original two points would have to pass
    through both (2,4) and (2,5). It cannot. The affine hull now fills the plane.
    The diagram clips the answer to a finite window **after** computing it.

    An equality proved on the exact iteration domain can simplify an address
    calculation. Replacing the iteration domain by that equality alone can execute
    extra stores.
    """)


@app.cell
def _(page):
    page.read(r"""
    Compare [a convex cover](48_hulls.py) with [a rational
    vertex](67_vertices.py).
    """)


@app.cell
def _(mo):
    answer = mo.ui.radio(
        ["Both", "Only the affine hull", "Neither"],
        label="Which model contains (4,9) before adding the third point?",
    )
    expected = "Only the affine hull"
    mo.as_html(answer)
    return answer, expected


@app.cell
def _(answer, expected, page):
    page.feedback(
        answer.value,
        expected,
        "The equation holds outside the segment too.",
        "Check x against the largest observed x.",
    )


if __name__ == "__main__":
    app.run()
