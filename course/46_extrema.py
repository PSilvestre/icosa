import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import icosa as ic
    import marimo as mo
    import diagrams
    from classroom import Lesson

    page = Lesson(46)
    return diagrams, ic, mo, page


@app.cell
def _(page):
    page.intro(r"""
    A camera scans rows first. In a partially masked image, which remaining pixel
    will it visit last? Maximizing each coordinate independently can invent a
    pixel outside the image.

    ## Compare one coordinate at a time

    In **lexicographic order** the earliest unequal coordinate decides. For
    two-dimensional points, (i,j) comes before (k,l) if i < k, or if i = k and j <
    l. A later coordinate can settle a tie but can never undo an earlier decision.

    Each row i in this triangle ends at column N − i. Find the first and last
    column of **each row**. Then ask for the last point of the **whole triangle**.
    """)


@app.cell
def _(mo):
    control = mo.ui.slider(
        1, 6, step=1, value=4, show_value=True, label="Maximum index N"
    )
    mo.as_html(control)
    return (control,)


@app.cell
def _(control, ic, mo):
    n = control.value
    rows = ic.Relation(f"{{ Row[i]->P[i,j]:0<=i<={n} and 0<=j<={n}-i }}")
    first = rows.lex_min()
    last = rows.lex_max()
    all_pixels = ic.Relation("{Image[]->P[i,j]}").restrict(target=rows.range())
    end = all_pixels.lex_max().range()
    assert end == ic.Set(f"{{P[{n},0]}}")
    assert last.is_single_valued()
    mo.show_code()
    return end, first, last, n, rows


@app.cell
def _(diagrams, end, first, last, mo, n, rows):
    _ends = {tuple(x) for _, x in last.range().points()}
    mo.vstack(
        [
            diagrams.lattice(
                "Crosses mark the last point in each row",
                range(n + 1),
                range(n + 1),
                {tuple(p) for _, p in rows.range().points()},
                removed=_ends,
            ),
            mo.md(
                f"**{first.range().count()} row starts** · final point **{end.points()[0][1]}**. Here row index i runs horizontally."
            ),
        ]
    )


@app.cell
def _(mo):
    mo.md(r"""
    ## The source determines the question

    With Row[i] as source, each fiber holds one row. Maximizing first fixes i,
    then chooses the largest j within that row. With a single Image[] as source,
    all pixels compete in one fiber. The largest i is N, leaving only j = 0. The
    independent maxima (N,N) fail i + j ≤ N for every positive N.

    An empty fiber has no last point. Neither does a row extending indefinitely to
    the right. Prove that a maximum exists before depending on it. If two
    operations share a timestamp, this timestamp alone cannot tell us which
    operation was last.
    """)


@app.cell
def _(page):
    page.read(r"""
    Use this ordering to find [the last writer](06_dependences.py) or [compare
    multi-coordinate clocks](08_schedules.py).
    """)


@app.cell
def _(mo):
    answer = mo.ui.radio(["(2, 0)", "(1, 9)"], label="Which comes first in row order?")
    expected = "(1, 9)"
    mo.as_html(answer)
    return answer, expected


@app.cell
def _(answer, expected, page):
    page.feedback(
        answer.value,
        expected,
        "The first coordinate already decides.",
        "Ignore the second coordinate until the first ties.",
    )


if __name__ == "__main__":
    app.run()
