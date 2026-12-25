import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import icosa as ic
    import marimo as mo
    import diagrams
    from classroom import Lesson

    page = Lesson(43)
    return diagrams, ic, mo, page


@app.cell
def _(page):
    page.intro(r"""
    A sampler keeps every third pixel starting at offset one. Its implementation
    counts iterations k. A later pass only knows the pixel coordinate x. Can we
    remove k without filling the holes between samples?

    ## An extra coordinate is a witness

    The equation x = 3k + 1 gives one point for each k. Bound k between 0 and 3.
    To **project** away k, keep x if at least one integer k completes the pair.
    That is precisely the meaning of an **existential quantifier**.

    The dots show the witness pairs. The boxed x labels show the projected set.
    Change the stride and predict the spacing of the boxes.
    """)


@app.cell
def _(mo):
    control = mo.ui.slider(1, 3, step=1, value=3, show_value=True, label="Stride s")
    mo.as_html(control)
    return (control,)


@app.cell
def _(control, ic, mo):
    s = control.value
    lifted = ic.Set(f"{{A[x,k]:0<=k<=3 and x={s}k+1}}")
    visible = lifted.project(1)
    hidden = ic.Set(f"{{A[x]:exists k:0<=k<=3 and x={s}k+1}}")
    direct = ic.Set(f"{{A[x]:1<=x<={3 * s + 1} and (x-1)%{s}=0}}")
    assert visible == hidden == direct
    mo.show_code()
    return lifted, visible


@app.cell
def _(diagrams, lifted, mo, visible):
    _dots = {tuple(p) for _, p in lifted.points()}
    mo.vstack(
        [
            diagrams.lattice(
                "Project each witness onto the x axis",
                range(11),
                range(4),
                _dots,
                axes=("x", "k"),
                project=True,
            ),
            mo.md(
                f"Visible coordinates **{sorted(x for _, [x] in visible.points())}**"
            ),
        ]
    )


@app.cell
def _(mo):
    mo.md(r"""
    ## Eliminate the quantifier by hand

    Let s be a fixed positive stride. Substituting k = (x − 1)/s into the bounds
    gives 1 ≤ x ≤ 3s + 1. That interval is necessary. For s = 3 it still includes
    2, whose only proposed witness would be 1/3.

    Require s to divide x − 1 as well. Conversely, if the bounds and divisibility
    test pass, (x − 1)/s is an integer in the required range, so it supplies a
    witness. We proved both directions.

    **Quantifier elimination** replaces a quantified formula with an equivalent
    test on the visible variables. Here a congruence does the job. In general
    several cases or floor divisions may be needed. The public projection
    operation specifies the result without requiring any one internal
    representation.
    """)


@app.cell
def _(page):
    page.read(r"""
    Compare this with [following a relation through a hidden middle
    point](40_composition.py) and [division with negative inputs](45_division.py).
    """)


@app.cell
def _(mo):
    answer = mo.ui.radio(["Yes", "No"], label="For stride 3, does x = 8 survive?")
    expected = "No"
    mo.as_html(answer)
    return answer, expected


@app.cell
def _(answer, expected, page):
    page.feedback(
        answer.value,
        expected,
        "Seven is not divisible by three.",
        "Subtract the offset first.",
    )


if __name__ == "__main__":
    app.run()
