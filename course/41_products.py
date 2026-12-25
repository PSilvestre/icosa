import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import icosa as ic
    import marimo as mo
    import diagrams
    from classroom import Lesson

    page = Lesson(41)
    return diagrams, ic, mo, page


@app.cell
def _(page):
    page.intro(r"""
    Two loops each have three visits. We want every pair in which the second visit
    is at least one step later. How many different distances do those pairs
    represent?

    ## Turn an arrow into a point

    The **Cartesian product** A × B pairs every member of A with every member of
    B. With three choices on each side we have nine pairs. Intersect the product
    with the order condition to remove impossible connections.

    **Wrapping** makes the entire pair one element of a set. Both endpoints retain
    their identity. In the picture, column i and row j designate a single pair.
    Each rising diagonal has a constant difference j − i. Increase the gap to
    remove one diagonal at a time.
    """)


@app.cell
def _(mo):
    control = mo.ui.slider(0, 2, step=1, value=1, show_value=True, label="Minimum gap")
    mo.as_html(control)
    return (control,)


@app.cell
def _(control, ic, mo):
    gap = control.value
    visits = ic.Set("{A[i]:0<=i<3}")
    pairs = visits.product(visits)
    keep = pairs & ic.Relation(f"{{A[i]->A[j]:j-i>={gap}}}")
    wrapped = keep.wrap()
    dist = ic.Relation(f"{{A[i]->Gap[d]:0<=i<3 and {gap}<=d and i+d<3}}")
    assert wrapped.unwrap() == keep
    assert wrapped.count() == (3 - gap) * (4 - gap) // 2
    assert dist.range().count() == 3 - gap
    mo.show_code()
    return dist, keep, wrapped


@app.cell
def _(diagrams, dist, keep, mo, wrapped):
    _points = {(i, j) for (_, [i]), (_, [j]) in keep.pairs()}
    mo.vstack(
        [
            diagrams.lattice("One dot per ordered pair", range(3), range(3), _points),
            mo.md(
                f"**{wrapped.count()} pairs** · {keep.domain().count()} distinct sources · {dist.range().count()} distances"
            ),
        ]
    )


@app.cell
def _(mo):
    mo.md(r"""
    ## Choose what to forget

    At gap one the pairs are (0,1), (0,2), (1,2). Projecting to sources gives 0
    and 1. Projecting to targets gives 1 and 2. Knowing both projections does not
    restore the pairs. Their Cartesian product would invent (1,1).

    To project to differences, introduce d = j − i. Substitute j = i + d in the
    bounds, then forget i by taking the range. Distances 1 and 2 survive. We can
    only subtract coordinates here because the two visits use the same coordinate
    system.

    A structured pair can itself be the endpoint of another relation. For example,
    a writer can supply a particular (reader, address) pair. Keeping that
    structure lets us distinguish two reads by the same statement.
    """)


@app.cell
def _(page):
    page.read(r"""
    Use the [projection rule](43_projection.py) to eliminate a coordinate or count
    wrapped pairs to [price recomputation](30_recomputation.py).
    A [path of length k](64_powers.py) uses a wrapped pair as its output.
    """)


@app.cell
def _(mo):
    answer = mo.ui.radio(
        ["Three", "Six", "Nine"],
        label="At gap zero, how many different distances survive?",
    )
    expected = "Three"
    mo.as_html(answer)
    return answer, expected


@app.cell
def _(answer, expected, page):
    page.feedback(
        answer.value,
        expected,
        "The possible distances are 0, 1 and 2.",
        "Group points by diagonal.",
    )


if __name__ == "__main__":
    app.run()
