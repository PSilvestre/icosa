import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import icosa as ic
    import marimo as mo
    import diagrams
    from classroom import Lesson

    page = Lesson(45)
    return diagrams, ic, mo, page


@app.cell
def _(page):
    page.intro(r"""
    Tile a line of pixels into groups of width three. Pixel 4 lies in tile 1 at
    lane 1. Where does pixel −1 belong? Truncating a quotient toward zero would
    put it in tile 0 with a negative lane.

    ## Derive a unique address

    Choose a positive constant s. We want to write an integer i as sq + r with 0 ≤
    r < s. Substituting r = i − sq gives a pair of linear inequalities.

    $$s q \le i < s(q+1).$$

    Adjacent intervals touch, with exactly one endpoint included. They partition
    the integers. Thus a unique q exists, namely the floor of i/s. The remainder
    is the distance from the left endpoint. Track the column for −1 while changing
    the width.
    """)


@app.cell
def _(mo):
    control = mo.ui.slider(2, 4, step=1, value=3, show_value=True, label="Tile width s")
    mo.as_html(control)
    return (control,)


@app.cell
def _(control, ic, mo):
    s = control.value
    address = ic.Relation(f"{{ X[i]->T[floor(i/{s}),i%{s}]:-4<=i<=4 }}")
    bounds = ic.Relation(f"{{ X[i]->T[q,r]:-4<=i<=4 and i={s}q+r and 0<=r<{s} }}")
    assert address == bounds
    assert address.is_injective() and address.is_single_valued()
    slots = {i: (q, r) for (_, [i]), (_, [q, r]) in address.pairs()}
    mo.show_code()
    return i, slots


@app.cell
def _(diagrams, i, slots):
    _xs = range(-4, 5)
    diagrams.trace(
        "Quotient and nonnegative remainder",
        _xs,
        [("Tile", [slots[i][0] for i in _xs]), ("Lane", [slots[i][1] for i in _xs])],
        focus={(0, 3), (1, 3)},
    )


@app.cell
def _(mo):
    mo.md(r"""
    ## A periodic coordinate and a growing coordinate

    Adding s to i increases q by one and leaves r unchanged. The lane is periodic.
    The tile number is a staircase. Together they retain the original coordinate,
    so this is a reversible change of representation.

    At width three, −1 = 3(−1) + 2. A backend whose signed integer division
    truncates toward zero must correct a negative remainder by adding s and
    subtracting one from the quotient. For nonnegative inputs no correction is
    needed.

    Both formulas stayed linear in the unknowns because we chose s before building
    the relation. Making s another unknown would introduce the product sq.
    """)


@app.cell
def _(page):
    page.read(r"""
    Use the same identity in [strip mining](10_tiles.py) and [quasi-affine
    functions](49_quasi.py).
    Inspect [the constraints behind the formula](65_constraints.py).
    """)


@app.cell
def _(mo):
    answer = mo.ui.radio(
        ["(−1, −1)", "(−2, 3)", "(−2, 1)"],
        label="At width four, which tile and lane hold −5?",
    )
    expected = "(−2, 3)"
    mo.as_html(answer)
    return answer, expected


@app.cell
def _(answer, expected, page):
    page.feedback(
        answer.value,
        expected,
        "Four times −2 plus 3 is −5, and 3 is a legal lane.",
        "Find the largest multiple of four at or below −5.",
    )


if __name__ == "__main__":
    app.run()
