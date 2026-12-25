import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import foundations
    import icosa as ic
    import marimo as mo
    from classroom import Lesson

    page = Lesson(49)
    return foundations, ic, mo, page


@app.cell
def _(page):
    page.intro(r"""
    Suppose every group of three pixels shares a header word. How many header
    boundaries have we crossed by the time we reach pixel i? A straight line would
    allow fractional headers. We need a staircase.

    ## Count the jumps

    An **affine** expression is a constant plus a sum of variables with constant
    coefficients. Its first difference along one axis is constant. The pure linear
    part has zero offset.

    A **quasi-affine** expression also allows integer floors of divisions by
    positive constants. These expressions can be nested and combined by addition
    and integer scaling. For width s the group index q(i) is the floor of i/s.
    Predict the first column with height two. Compare widths two and four.
    """)


@app.cell
def _(mo):
    control = mo.ui.slider(
        2, 4, step=1, value=3, show_value=True, label="Group width s"
    )
    mo.as_html(control)
    return (control,)


@app.cell
def _(control, ic, mo):
    s = control.value
    graph = ic.Relation(f"{{Pixel[i]->Group[floor(i/{s})]:{-s - 1}<=i<=8}}")
    q = {i: j for (_, [i]), (_, [j]) in graph.pairs()}
    negative = graph.T.image(ic.Set("{Group[-1]}"))
    assert negative == ic.Set(f"{{Pixel[i]:{-s}<=i<0}}")
    assert graph.is_single_valued()
    assert all(q[i + s] == q[i] + 1 for i in range(-s - 1, 9 - s))
    mo.show_code()
    return negative, q, s


@app.cell
def _(foundations, negative, q, s):
    foundations.stairs(s, q, {i for _, [i] in negative.points()})


@app.cell
def _(mo):
    mo.md(r"""
    ## The graph is still a relation

    The staircase satisfies sq ≤ i < s(q+1). For each i exactly one integer q
    works. We can therefore represent the function by its **graph**, a
    single-valued relation, and evaluate it by taking the image of one input.

    Write i = sk + r with 0 ≤ r < s. On inputs sharing residue r we have q = (i −
    r)/s, an affine formula on that progression. The pattern of jumps repeats, but
    the values themselves grow. This distinction will matter when we count visits.

    A negative input is an excellent test of a generated implementation. With s =
    3, q(−1) is −1. A division that rounds toward zero would put the pixel in the
    wrong group.
    """)


@app.cell
def _(page):
    page.read(r"""
    Derive the [quotient and remainder](45_division.py) or split the domain into
    [pieces with different formulas](50_pieces.py).
    """)


@app.cell
def _(mo):
    answer = mo.ui.radio(
        ["The group number", "The pattern of jumps"],
        label="For width three, what repeats every three positions?",
    )
    expected = "The pattern of jumps"
    mo.as_html(answer)
    return answer, expected


@app.cell
def _(answer, expected, page):
    page.feedback(
        answer.value,
        expected,
        "Moving three steps crosses exactly one boundary.",
        "Compare positions 0 and 3.",
    )


if __name__ == "__main__":
    app.run()
