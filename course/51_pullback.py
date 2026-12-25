import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import icosa as ic
    import marimo as mo
    import diagrams
    from classroom import Lesson

    page = Lesson(51)
    return diagrams, ic, mo, page


@app.cell
def _(page):
    page.intro(r"""
    A camera stores a row in reverse order. A device assigns pairs of stored
    pixels to banks. Which bank serves each original pixel?

    ## Carry a formula back to its input

    Let g map a logical pixel to its stored address. Let f map an address to a
    bank. Substituting g(i) for the variable of f gives the **pullback** of f
    along g, written $f \circ g$. Start on the left and follow the highlighted
    path. Predict where the first boundary between banks occurs in logical order.

    In the example, g(i) = 5 − i. The bank formula is the floor of the address
    divided by two. Compute it both by composition and by substitution.
    """)


@app.cell
def _(mo):
    control = mo.ui.slider(
        0, 5, step=1, value=1, show_value=True, label="Logical pixel"
    )
    mo.as_html(control)
    return (control,)


@app.cell
def _(control, ic, mo):
    i = control.value
    layout = ic.Relation("{ I[x]->A[5-x]:0<=x<6 }")
    bank = ic.Relation("{ A[y]->B[floor(y/2)]:0<=y<6 }")
    actual = layout.then(bank)
    substitution = ic.Relation("{ I[x]->B[floor((5-x)/2)]:0<=x<6 }")
    assert actual == substitution
    value = actual.image(ic.Set(f"{{ I[{i}] }}"))
    assert value.count() == 1
    mo.show_code()
    return bank, i, layout, value


@app.cell
def _(bank, diagrams, i, layout, mo, value):
    def _edges(r):
        return [(x, y) for (_, [x]), (_, [y]) in r.pairs()]

    mo.vstack(
        [
            diagrams.arrows(
                "Read the path from logical pixel to bank",
                [("Logical", range(6)), ("Stored", range(6)), ("Bank", range(3))],
                [_edges(layout), _edges(bank)],
                start=i,
            ),
            mo.md(
                f"Input **{i}** goes to address **{5 - i}** and bank **{value.points()[0][1][0]}**."
            ),
        ]
    )


@app.cell
def _(mo):
    mo.md(r"""
    ## Combine functions without losing their domains

    The composed function exists only where g is defined and g(i) lies in the
    domain of f. If the last address is missing from the bank table, logical pixel
    zero loses its answer.

    Two functions of the same input can be combined in several ways. A **sum**
    adds their values where both are defined. A **paired output** keeps both
    values as a tuple. For example, bank and lane together recover the address. A
    **union** joins graphs and requires agreement on overlaps to remain
    single-valued.

    An independent product takes two different inputs and applies one function to
    each. Neither type of product requires multiplying two variable values.
    Multiplying variable values can leave the quasi-affine class.
    """)


@app.cell
def _(page):
    page.read(r"""
    Compare [relational composition](40_composition.py) with [padding a physical
    row](26_layouts.py).
    """)


@app.cell
def _(mo):
    answer = mo.ui.radio(
        ["The layout g", "The bank rule f"],
        label="Which function acts first in f composed with g?",
    )
    expected = "The layout g"
    mo.as_html(answer)
    return answer, expected


@app.cell
def _(answer, expected, page):
    page.feedback(
        answer.value,
        expected,
        "The bank rule consumes a stored address.",
        "Read the nested expression f(g(i)) from inside out.",
    )


if __name__ == "__main__":
    app.run()
