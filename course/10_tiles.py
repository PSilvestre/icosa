import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import figures
    import icosa as ic
    import marimo as mo
    import schedules
    from classroom import Lesson

    page = Lesson(10)
    return figures, ic, mo, page, schedules


@app.cell
def _(page):
    page.intro(
        """
    Each cell of a 4 × 4 grid reads its neighbours above and to the left when present.
    We want to finish one square block before starting the next.
    What happens at the boundary when the block width does not divide four?
    """,
    )


@app.cell
def _(mo):
    mo.md(r"""
    ## Give each cell a block address

    In a cache, nearby cells can share recently loaded data. **Tiling**
    tries to finish a small neighbourhood while those data are available.
    A tile is a group of iterations. Integer division gives its address.

    At width three, rows 0, 1 and 2 have tile row 0. Row 3 starts tile
    row 1. In the grid each entry is the pair of tile indices. Green
    marks the tile containing the bottom right cell. Predict how it changes
    when you move the width from two to three.
    """)


@app.cell
def _(mo):
    control = mo.ui.slider(2, 4, step=1, value=3, show_value=True, label="Tile side b")
    mo.as_html(control)
    return (control,)


@app.cell
def _(b, tiles):
    from diagrams import trace as _trace

    _owner = {tuple(p): tuple(t) for (_, p), (_, t) in tiles.pairs()}
    _trace(
        "Tile containing each grid cell",
        range(4),
        [(f"Row {i}", [f"{i // b},{j // b}" for j in range(4)]) for i in range(4)],
        focus={p for p, t in _owner.items() if t == _owner[3, 3]},
    )


@app.cell
def _(control, ic):
    b = control.value
    _grid = ic.Set("{ A[i,j] : 0 <= i < 4 and 0 <= j < 4 }")
    _edges = ic.Relation("{ A[i,j] -> A[i+1,j]; A[i,j] -> A[i,j+1] }")
    _problem = ic.Problem(_grid, _edges)
    _scan = ic.Relation("{ A[i,j] -> [i,j] }").restrict(_grid)
    _schedule = ic.Schedule.from_map(_problem, _scan)
    _clock = _schedule.edit([ic.Edit.tile([b, b])]).map()
    _problem.check(_clock)
    _ordered = sorted(_clock.pairs(), key=lambda pair: pair[1][1])
    _visits = [tuple(p) for (_, p), _ in _ordered]
    _cells = [(i, j) for i in range(4) for j in range(4)]
    assert _visits == sorted(_cells, key=lambda p: (p[0] // b, p[1] // b, *p))

    _i, _j = ic.indices("i", "j")
    _A, _Tile = ic.spaces("A", "Tile")
    tiles = _A[_i, _j].to(_Tile[_i // b, _j // b]).restrict(_grid)
    return b, tiles


@app.cell
def _(b, mo, tiles):
    mo.md(f"""
    *Strip mining* inserts a block number `i // b` before the original loop.
    Tiling two loops gives the order `[i // b, j // b, i, j]`.

    ```python
    schedule = ic.Schedule.from_map(problem, scan)
    tiled = schedule.edit([ic.Edit.tile([b, b])])
    ```

    Icosa checks the row scan, then checks the edited schedule against the same
    rules. Moving right or down can only increase a tile coordinate or advance
    within the tile.

    With **b = {b}** the 16 cells occupy **{tiles.range().count()} tiles**.
    Follow one tile back to the cells that land there.
    """)


@app.cell
def _(figures, tiles):
    figures.inspect_plot(tiles.plot())


@app.cell
def _(mo):
    mo.md(r"""
    ## When two tiles wait for each other

    The example above works because neither tile index ever decreases along
    an edge. Change the stencil so each cell reads both diagonal neighbours
    in the preceding row when present. Arrows run from writer to reader.
    The tile at the arrowhead waits for the tile at its tail. When an
    internal boundary exists, follow the two arrows that cross it.
    Can either tile finish first?

    Skew the column to `i+j` before dividing it into blocks. Along the two
    diagonal directions this sum increases by two or stays constant.
    """)


@app.cell
def _(b, diagonals, schedules, skewed, tiles):
    schedules.tiles(b, tiles, skewed, diagonals)


@app.cell
def _(b, ic, tiles):
    _cells = tiles.domain()
    diagonals = ic.Relation("{ A[i,j] -> A[i+1,j+1]; A[i,j] -> A[i+1,j-1] }").restrict(
        _cells, _cells
    )
    skewed = ic.Relation(
        f"{{ A[i,j] -> Tile[floor(i/{b}),floor((i+j)/{b})] }}"
    ).restrict(_cells)
    cycle = None
    for _name, _group in [("Square", tiles), ("Skewed", skewed)]:
        _blocks = _group.range()
        _arrows = _group.T.then(diagonals).then(_group) - _blocks.identity()
        _problem = ic.Problem(_blocks, _arrows)
        _cycle = _problem.diagnose_cycle()
        assert (_cycle is not None) == (_name == "Square" and b < 4)
        if _cycle is None:
            _clock = ic.Relation("{ Tile[i,j] -> [i,j] }").restrict(_blocks)
            _problem.check(_clock)
        else:
            cycle = _cycle
    return cycle, diagonals, skewed


@app.cell
def _(cycle, mo):
    _result = (
        "The square tiles form a cycle even though the original points admit a row scan."
        if cycle is not None
        else "There is only one square tile, so there is no cycle between tiles."
    )
    mo.md(f"""
    **{_result}** Icosa checks all 16 cells. After skewing, tile row then
    tile column respects every edge between distinct tiles.
    """)


@app.cell
def _(cycle, figures):
    figures.inspect_plot(cycle.plot()) if cycle is not None else None


@app.cell
def _(page):
    page.read(r"""
    The same tile boundaries determine [which inputs a tile
    needs](29_footprints.py). A legal order alone tells us little about the
    cost of moving them.
    To keep the outer loop intact, [tile just one band](73_bands.py).
    """)


@app.cell
def _(b, ic, mo, tiles):
    _last = ic.Space("Tile")
    _k = 3 // b
    _count = tiles.preimage(_last[_k, _k].where()).count()
    assert _count == (4 - b * _k) ** 2
    answer = mo.ui.radio(
        ["1", "4", "9", "16"],
        label="How many cells belong to the tile containing A[3,3]?",
    )
    expected = str(_count)
    mo.as_html(answer)
    return answer, expected


@app.cell
def _(answer, expected, page):
    page.feedback(
        answer.value,
        expected,
        "Each axis stops at index 3. Only cells in the original domain execute.",
        "Find the last multiple of b at or below 3. Count from there through 3 on each axis.",
    )


if __name__ == "__main__":
    app.run()
