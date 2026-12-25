import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import figures as f
    import icosa as ic
    import marimo as mo
    from classroom import Lesson

    page = Lesson(45)
    return f, ic, mo, page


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
    is the distance from the left endpoint. Find −1 in the table. Read its tile
    above and its lane on the left. Change the width and follow the same pixel.
    """)


@app.cell
def _(mo):
    control = mo.ui.slider(2, 4, step=1, value=4, show_value=True, label="Tile width s")
    mo.as_html(control)
    return (control,)


@app.cell
def _(control, mo):
    _limit = 2 * control.value
    pixel = mo.ui.slider(
        -_limit, _limit - 1, step=1, value=-1, show_value=True, label="Pixel"
    )
    mo.as_html(pixel)
    return (pixel,)


@app.cell
def _(control, ic, mo):
    s = control.value
    window = f"{-2 * s}<=i<{2 * s}"
    address = ic.Relation(f"{{ X[i]->T[floor(i/{s}),i%{s}]:{window} }}")
    bounds = ic.Relation(f"{{ X[i]->T[q,r]:{window} and i={s}q+r and 0<=r<{s} }}")
    assert address == bounds
    assert address.is_injective() and address.is_single_valued()
    slots = {i: (q, r) for (_, [i]), (_, [q, r]) in address.pairs()}
    mo.show_code()
    return address, s, slots


@app.cell
def _(f, pixel, s, slots):
    _x = pixel.value
    _q, _r = slots[_x]
    _pixels = {slot: i for i, slot in slots.items()}
    _tiles = range(-2, 2)
    _rows = []
    for _lane in range(s):
        _cells = f.th(_lane)
        for _tile in _tiles:
            _i = _pixels[_tile, _lane]
            _style = "done" if _tile == _q or _lane == _r else ""
            _cells += f.td(f.minus(_i), "now" if _i == _x else _style)
        _rows.append(f.row(_cells))
    _table = f.table(
        "Pixel by tile and lane",
        ["Lane ↓", *(f"Tile {f.minus(t)}" for t in _tiles)],
        "".join(_rows),
    )
    f.study(
        "Which tile and lane hold this pixel?",
        f'<div class="bounded">{_table}</div>'
        + f.key(
            (f"Tile {f.minus(_q)} · lane {_r}", "now"), ("Same tile or lane", "done")
        ),
        f"Tile width s = {s}. Each cell is a pixel index. Floor division rounds down. "
        f"Pixel {f.minus(_x)} belongs to tile {f.minus(_q)} and lane {_r}. "
        f"<b>{s} × ({f.minus(_q)}) + {_r} = {f.minus(_x)}.</b>",
        f"Why can’t tile 0 use lane {s}? Lanes run from 0 to {s - 1}. "
        f"Pixel {s} starts tile 1 at lane 0.",
    )


@app.cell
def _(address, f):
    f.inspect_plot(address.plot())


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
