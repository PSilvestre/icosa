import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import figures as f
    import icosa as ic
    import marimo as mo
    from classroom import Lesson

    page = Lesson(29)
    return f, ic, mo, page


@app.cell
def _(page):
    page.intro(
        """
    Eight outputs use nine samples and one shared offset.
    Each output adds `X[i] + X[i+1] + Bias[]`. A tile computes several
    consecutive outputs. Which inputs must it have on hand?
    """
    )


@app.cell
def _(mo):
    mo.md(r"""
    ## Draw a boundary around a group of outputs

    At width four the first tile computes outputs 0 through 3. Its left
    end needs sample 0. Its right end needs sample 4. The intervening
    samples supply two neighbouring outputs but need only one copy
    inside the tile. The same scalar Bias contributes to every output.

    Each column below represents a tile. Read across a row to see which
    tiles need the same input. Compare a boundary sample with Bias.
    """)


@app.cell
def _(mo):
    control = mo.ui.slider(
        2, 5, step=1, value=4, show_value=True, label="Outputs per tile"
    )
    mo.as_html(control)
    return (control,)


@app.cell
def _(f, footprint, width):
    _used = {
        (t, p[0] if name == "X" else 9) for (_, [t]), (name, p) in footprint.pairs()
    }
    _tiles = range((8 + width - 1) // width)
    _rows = []
    for _i in range(10):
        _count = sum((t, _i) in _used for t in _tiles)
        _cells = "".join(
            f.td("●", "now" if _count > 1 else "done")
            if (t, _i) in _used
            else f.td("", "idle")
            for t in _tiles
        )
        _rows.append(f.row(f.th(f"X[{_i}]" if _i < 9 else "Bias") + _cells))
    f.study(
        "Which inputs occur in several tiles?",
        f.table(
            "Distinct inputs by tile",
            ["Input", *(f"Tile {t}" for t in _tiles)],
            "".join(_rows),
            "cost",
        )
        + f.key(("One tile", "done"), ("Shared", "now")),
        "A boundary sample supplies two neighbours. Bias supplies every tile.",
    )


@app.cell
def _(control, ic, mo):
    width = control.value
    groups = ic.Relation(f"{{ Y[i] -> Tile[floor(i/{width})] : 0<=i<8 }}")
    reads = ic.Relation("{ Y[i] -> X[i]; Y[i] -> X[i+1]; Y[i] -> Bias[] }")
    footprint = groups.T.then(reads)
    size = footprint.fibers(["tile"]).cardinality()
    mo.show_code()
    return footprint, size, width


@app.cell
def _(footprint, mo, size, width):
    _tiles = range((8 + width - 1) // width)
    _rows = [
        "| Tile | Output indices | Sample indices | Inputs including Bias |",
        "|---|---|---|---|",
    ]
    for _t in _tiles:
        _start = _t * width
        _stop = min(_start + width, 8)
        _count = size(tile=_t)
        assert _count == _stop - _start + 2
        _rows.append(f"| {_t} | {_start}–{_stop - 1} | {_start}–{_stop} | {_count} |")
    assert footprint.range().count() == 10
    mo.vstack(
        [
            mo.md("""
    A tile's **footprint** contains each input it needs once. Reverse
    the grouping with `groups.T` to find the outputs in the tile, then
    follow their reads. The last tile can be shorter than the others.
    """),
            mo.md("\n".join(_rows)),
            mo.md("""
    Find `Bias[]` in the diagram. Every tile reads the same offset.
    Now find `X[4]`. Does it belong to one tile or two?
    """),
        ]
    )


@app.cell
def _(f, footprint):
    f.inspect_plot(footprint.plot())


@app.cell
def _(mo):
    mo.md("""
    Reverse the footprint to count tiles per input. The key `("X", 1)`
    selects samples with one index. `("Bias", 0)` selects the scalar.
    """)


@app.cell
def _(footprint, mo, width):
    consumers = footprint.T.by_source()
    tiles_per_sample = consumers["X", 1].fibers(["index"]).cardinality()
    tiles_per_bias = consumers["Bias", 0].fibers([]).count()
    assert tiles_per_bias == (8 + width - 1) // width
    mo.show_code()
    return (tiles_per_sample,)


@app.cell
def _(mo):
    mo.md(r"""
    ## Count in the direction the question asks

    A **fiber** fixes one side of a relation and keeps the matches on
    the other side. Fixing a tile tells us what to load. Fixing an input
    tells us which tiles could share it. A tile with k outputs needs
    k + 1 consecutive samples and the bias, for k + 2 distinct inputs.
    This count helps a compiler decide whether a tile fits in local memory.
    """)


@app.cell
def _(page):
    page.read(r"""
    Compare adjacent footprints before adding their sizes. Their intersection
    is the starting point for [measuring repeated work](30_recomputation.py).
    """)


@app.cell
def _(mo, tiles_per_sample, width):
    expected = str(tiles_per_sample(index=4))
    assert int(expected) == len({3 // width, 4 // width})
    answer = mo.ui.radio(
        ["1", "2", "3"], label="How many tiles need X[4] at this width?"
    )
    mo.as_html(answer)
    return answer, expected


@app.cell
def _(answer, expected, page, width):
    page.feedback(
        answer.value,
        expected,
        f"Y[3] belongs to tile {3 // width} and Y[4] to tile {4 // width}. "
        "Count distinct tile numbers.",
        "X[4] contributes to Y[3] and Y[4]. Use the output indices in the table.",
    )


if __name__ == "__main__":
    app.run()
