import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import icosa as ic
    import marimo as mo
    import diagrams
    from classroom import Lesson

    page = Lesson(40)
    return diagrams, ic, mo, page


@app.cell
def _(page):
    page.intro(r"""
    A blur reads neighbouring pixels. A machine stores each pair of adjacent
    pixels on one device. For one output, which devices must respond?

    ## Follow the middle coordinate

    Write R for the relation from output to pixel and S for the relation from
    pixel to device. The pair (y,d) belongs to their **composition** if some x
    satisfies both (y,x) in R and (x,d) in S. In Icosa, `R.then(S)` reads in
    traversal order. In function notation the same order is $S \circ R$.

    Pick an output. Trace its two green paths before looking at the device count.
    Grey paths belong to other outputs.
    """)


@app.cell
def _(mo):
    control = mo.ui.slider(0, 4, step=1, value=1, show_value=True, label="Output y")
    mo.as_html(control)
    return (control,)


@app.cell
def _(control, ic, mo):
    y = control.value
    read = ic.Relation("{Y[i]->X[j]:0<=i<5 and i<=j<=i+1}")
    owner = ic.Relation("{X[j]->D[floor(j/2)]:0<=j<6}")
    one = ic.Set(f"{{ Y[{y}] }}")
    need = read.then(owner).restrict(one)
    assert need == read.restrict(one).then(owner)
    assert need.T == owner.T.then(read.T).restrict(target=one)
    assert need.range().count() == 1 + y % 2
    mo.show_code()
    return need, owner, read, y


@app.cell
def _(diagrams, mo, need, owner, read, y):
    def _edges(r):
        return [(i, j) for (_, [i]), (_, [j]) in r.pairs()]

    mo.vstack(
        [
            diagrams.arrows(
                "Every green path supplies the selected output",
                [("Output", range(5)), ("Pixel", range(6)), ("Device", range(3))],
                [_edges(read), _edges(owner)],
                start=y,
            ),
            mo.md(f"Y[{y}] needs **{need.range().count()}** distinct devices."),
        ]
    )


@app.cell
def _(mo):
    mo.md(r"""
    ## Why two paths can give one pair

    For y = 0 the middle witnesses are 0 and 1. Both lead to device 0, so the
    composed relation contains one pair from that output. For y = 1 the witnesses
    are 1 and 2, on opposite sides of a storage boundary. We get two pairs.

    A **restriction** drops pairs whose source or target lies outside a chosen
    set. Restricting the first source commutes with composition because the same y
    survives either way. Filtering the middle pixels is different. Once x has
    disappeared we cannot tell which path supplied an endpoint.

    The transpose reverses every arrow. To retrace a two-step path we must also
    reverse the order of the two relations.
    """)


@app.cell
def _(page):
    page.read(r"""
    Keep the path itself using [wrapped pairs](41_products.py). The same
    composition finds [remote pixels](27_shards.py).
    """)


@app.cell
def _(mo):
    answer = mo.ui.radio(
        ["One", "Two"],
        label="If two paths have the same endpoints, how many composed pairs do they give?",
    )
    expected = "One"
    mo.as_html(answer)
    return answer, expected


@app.cell
def _(answer, expected, page):
    page.feedback(
        answer.value,
        expected,
        "A relation is a set of pairs. Neither the path nor its multiplicity survives.",
        "Identify the two endpoints.",
    )


if __name__ == "__main__":
    app.run()
