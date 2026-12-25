import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import icosa as ic
    import marimo as mo
    import diagrams
    from classroom import Lesson

    page = Lesson(73)
    return diagrams, ic, mo, page


@app.cell
def _(page):
    page.intro(r"""
    An image has three rows of five pixels. The outer loop streams rows. A vector
    unit handles small groups of columns. How can we tile the columns without
    moving any work across rows?

    ## Split the coordinates first

    A **band** groups consecutive time coordinates. A schedule made from [i,j]
    starts with one band containing both coordinates. Split it just before j. Now
    band 0 contains i and band 1 contains j.

    Tiling band 1 with width w adds the tile number floor(j/w) before j. Compare
    the new clock with the old one for columns 1 and 2. Try a width that does not
    divide five.
    """)


@app.cell
def _(mo):
    control = mo.ui.slider(
        2, 4, step=1, value=2, show_value=True, label="Columns per tile"
    )
    mo.as_html(control)
    return (control,)


@app.cell
def _(control, ic, mo):
    w = control.value
    work = ic.Set("{P[i,j]:0<=i<3 and 0<=j<5}")
    right = ic.Relation("{P[i,j]->P[i,j+1]}").restrict(work, work)
    p = ic.Problem(work, right)
    clock = ic.Relation("{P[i,j]->[i,j]}").restrict(work)
    plain = ic.Schedule.from_map(p, clock)
    tiled = plain.rewrite(
        [
            ic.Rewrite.split_band([], 0, 1),
            ic.Rewrite.tile_band([], 1, [w]),
        ]
    )
    p.check(tiled)
    bands = tiled.groups()[0].bands
    assert [(a, b) for a, b, _, _ in bands] == [(0, 1), (1, 3)]
    assert tiled.order() == plain.order()
    assert tiled.schedule_map == ic.Relation(
        f"{{P[i,j]->[i,floor(j/{w}),j]}}"
    ).restrict(work)
    mo.show_code()
    return (tiled,)


@app.cell
def _(diagrams, tiled):
    _t = {tuple(p): stamp for (_, p), (_, stamp) in tiled.schedule_map.pairs()}
    diagrams.trace(
        "Time coordinates · row, tile, column",
        range(5),
        [
            (f"i={i}", [",".join(map(str, _t[i, j])) for j in range(5)])
            for i in range(3)
        ],
        focus={(i, j) for (i, j), (_, tile, _) in _t.items() if tile % 2 == 1},
    )


@app.cell
def _(mo):
    mo.md(r"""
    ## Why the traversal still agrees

    Different rows are decided by i alone. In one row, increasing j never
    decreases the tile number. Inside a tile, j breaks the tie. Thus the original
    order of every pair survives, even across a short final tile.

    At width two the tile numbers are 0, 0, 1, 1, 2. Green marks odd tiles. The
    last coordinate still holds the original column number. A lane within the tile
    would instead be the remainder.

    Group metadata uses half-open ranges of levels. The interval [1,3) contains
    the tile and column coordinates. Merging adjacent bands can change this
    grouping without changing a single time.
    """)


@app.cell
def _(page):
    page.read(r"""
    Compare [strip mining](10_tiles.py) with [the scan that enumerates a
    clock](76_scans.py).
    """)


@app.cell
def _(mo):
    answer = mo.ui.radio(
        ["1,1,4", "1,1,1", "1,2,4"], label="At width 3, what clock does P[1,4] receive?"
    )
    expected = "1,1,4"
    mo.as_html(answer)
    return answer, expected


@app.cell
def _(answer, expected, page):
    page.feedback(
        answer.value,
        expected,
        "Column 4 lies in tile 1 and the clock keeps the original column.",
        "Divide the column by three and take the floor.",
    )


if __name__ == "__main__":
    app.run()
