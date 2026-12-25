import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import figures as f
    import icosa as ic
    import marimo as mo
    import systems
    from classroom import Lesson

    page = Lesson(30)
    return f, ic, mo, page, systems


@app.cell
def _(page):
    page.intro(
        """
    A filter first squares nine samples to make `Mid[0]` through `Mid[8]`.
    Then it averages adjacent squares to make eight outputs.
    We can store all nine squares or compute them in independent tiles.
    How many extra squares do we compute to use less temporary storage?
    """
    )


@app.cell
def _(mo):
    mo.md(r"""
    ## Spend arithmetic to save storage

    ```python
    for i in range(9):
        Mid[i] = X[i] * X[i]
    for i in range(8):
        Y[i] = (Mid[i] + Mid[i + 1]) / 2
    ```

    A **materialized** intermediate is saved for later reads. A compiler
    can instead regenerate part of it when the next tile starts. This is
    safe here because squaring has no side effects and the inputs stay fixed.

    Each row shows the squares one tile computes. Green marks squares
    already computed in an earlier tile. Try two tiles, then a single tile.
    """)


@app.cell
def _(mo):
    control = mo.ui.slider(
        1, 8, step=1, value=4, show_value=True, label="Outputs per tile"
    )
    mo.as_html(control)
    return (control,)


@app.cell
def _(required, width):
    from diagrams import trace as _trace

    _pairs = {(t, i) for (_, [t]), (_, [i]) in required.pairs()}
    _trace(
        "Occurrences of each intermediate square",
        range(9),
        [
            (f"Tile {t}", ["●" if (t, i) in _pairs else None for i in range(9)])
            for t in range((8 + width - 1) // width)
        ],
        focus={(t, i) for t, i in _pairs if (t - 1, i) in _pairs},
    )


@app.cell
def _(ic, mo):
    reads = ic.Relation("{ Y[i] -> Mid[i]; Y[i] -> Mid[i+1] }")
    plans = {}
    costs = {}
    for _w in range(1, 9):
        _groups = ic.Relation(f"{{ Y[i] -> Tile[floor(i/{_w})] : 0<=i<8 }}")
        _need = _groups.T.then(reads)
        plans[_w] = _need
        _extra = _need.wrap().count() - _need.range().count()
        _peak = _need.fibers(["tile"]).cardinality().maximum()
        costs[_w] = _extra, _peak
    mo.show_code()
    return costs, plans


@app.cell
def _(control, costs, plans):
    width = control.value
    required = plans[width]
    shared = required.range().count()
    independent = required.wrap().count()
    _extra, slots = costs[width]
    assert independent - shared == _extra
    return independent, required, shared, slots, width


@app.cell
def _(independent, mo, shared, slots, width):
    _tiles = (8 + width - 1) // width
    _strategy = "1 tile" if _tiles == 1 else f"{_tiles} independent tiles"
    assert shared == 9
    assert independent == 8 + _tiles
    assert slots == width + 1
    mo.md(f"""
    Assume one tile runs at a time. It computes each square it needs once,
    holds them all until it finishes, then discards them. Only squares
    occupy the temporary array in this model.

    | Strategy | Squares computed | Temporary slots |
    |---|---|---|
    | Store once for all outputs | {shared} | {shared} |
    | {_strategy} | {independent} | {slots} |

    `range().count()` counts each square once. `wrap()` keeps
    the pair of tile and square, so the same square can count in two
    tiles. Trace `Mid[4]` at width four to see the shared boundary.
    """)


@app.cell
def _(costs, f, systems, width):
    _extra, _slots = costs[width]
    _status = "fits" if _slots <= 5 else "exceeds the cap"
    f.study(
        "Which tile width wins with five slots?",
        systems.frontier(
            costs,
            5,
            across=("Extra", range(8)),
            up=("slots", range(1, 10)),
            selected=width,
        ),
        "Each dot names a width. ● marks the frontier. ○ means a narrower width repeats the same work. "
        "The dashed line is the five-slot budget. The box marks your extra square operations.",
        f"Width {width} needs {_slots} slots and {_status}. It repeats {_extra} square operations. "
        "The ring marks width 4. It repeats just one square and uses all five slots.",
    )


@app.cell
def _(f, required):
    f.inspect_plot(required.plot())


@app.cell
def _(mo):
    mo.md(r"""
    ## Account for the overlap

    Every tile adds one sample beyond its output count. Summing over
    tiles gives eight plus the number of tiles. The original loop computes
    nine squares. Subtracting gives exactly one extra square per internal
    boundary. Keeping a single boundary value across tiles removes that
    extra arithmetic but creates a dependence between successive tiles.
    A compiler must weigh that loss of independence against the storage
    saved.
    """)


@app.cell
def _(page):
    page.read(r"""
    Place these choices on a [Pareto frontier](21_frontier.py). Would you
    still choose the same tile width if the intermediate buffers were twice as
    large?
    """)


@app.cell
def _(independent, mo, shared):
    expected = str(independent - shared)
    answer = mo.ui.radio(
        ["0", "1", "2", "3", "7"],
        label="How many square operations could we avoid by carrying the last square into the next tile?",
    )
    mo.as_html(answer)
    return answer, expected


@app.cell
def _(answer, expected, page, width):
    _boundaries = list(range(width, 8, width))
    _shared = ", ".join(f"Mid[{i}]" for i in _boundaries)
    page.feedback(
        answer.value,
        expected,
        f"Each boundary repeats one square. The repeated squares are {_shared}."
        if _boundaries
        else "All outputs fit in one tile, so there is no boundary to cross.",
        "Count the boundaries between tiles. Each boundary square has two readers in different tiles.",
    )


if __name__ == "__main__":
    app.run()
