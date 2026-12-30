import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import marimo as mo
    from lesson import navigation, show, solution

    return mo, navigation, show, solution


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    # 11. Footprints and communication

    If only a part of a result is needed, only a part of the work is necessary. This notebook
    computes which inputs a group of instances needs, and which data several devices must
    exchange.

    We use a program with two stages. `M` squares its input, and `Y` adds two neighbours.

    ```c
    for (i = 0; i <= 8; ++i)
    M:  m[i] = x[i] * x[i];
    for (i = 0; i < 8; ++i)
    Y:  y[i] = m[i] + m[i+1];
    ```
    """)


@app.cell
def _(show):
    import icosa as ic

    show()
    return (ic,)


@app.cell
def _(ic, show):
    outputs = ic.Set("{ Y[i] : 0 <= i < 8 }")
    needs = ic.Relation("{ Y[i] -> M[i]; Y[i] -> M[i+1] }").restrict(outputs)
    show()
    return needs, outputs


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Footprints

    `needs` leads from an instance to the values that it reads. The image of a group of
    instances is its **footprint**. It contains everything the group needs.
    """)


@app.cell
def _(ic, needs, show):
    wanted = ic.Set("{ Y[2]; Y[3] }")
    show(needs.image(wanted).points())


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    Two outputs need three values of `M`, because they share `M[3]`.

    In a program with more stages, repeat this step from the last stage to the first one.

    **Exercise.** `Z[i]` adds `Y[i]` and `Y[i+1]`. Which values of `M` does `Z[2]` need?
    """)


@app.cell(hide_code=True)
def _(ic, needs, solution):
    third_stage = ic.Relation("{ Z[i] -> Y[i]; Z[i] -> Y[i+1] }")
    solution(
        third_stage.then(needs).image(ic.Set("{ Z[2] }")).points(),
        "`Z[2]` needs `Y[2]` and `Y[3]`, and these need `M[2]`, `M[3]` and `M[4]`. Every stage "
        "makes the footprint larger by one.",
    )


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Tiles that recompute values

    We split the outputs into tiles of equal size. Every tile computes the values of `M` that
    it needs, and no tile waits for another one.
    """)


@app.cell
def _(ic, needs, outputs, show):
    def tile_footprints(size, needs):
        tiles = ic.Relation(f"{{ Y[i] -> Tile[floor(i/{size})] }}").restrict(outputs)
        return tiles.T.then(needs)

    show(tile_footprints(4, needs).pairs())
    return (tile_footprints,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    Both tiles need `M[4]`, so it is computed twice. Smaller tiles share more values and
    compute more of them again:
    """)


@app.cell
def _(needs, show, tile_footprints):
    def work(size, needs):
        return len(tile_footprints(size, needs).pairs())

    show({size: work(size, needs) for size in (1, 2, 4, 8)})
    return (work,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    The program needs only 9 different values. There is a choice:

    | | Computed values of `M` | Consequence |
    |:--|:--|:--|
    | Compute each value once | 9 | Tiles that share a value depend on each other, or `M` runs completely before `Y` and all 9 values need memory |
    | Recompute per tile | 9 to 16 | Tiles are independent, and each one stores only its footprint |

    **Exercise.** `Y[i]` now reads three values: `M[i]`, `M[i+1]` and `M[i+2]`. How many values
    do tiles of size 4 compute, and how many of them are repeated?
    """)


@app.cell(hide_code=True)
def _(ic, outputs, solution, work):
    three_points = ic.Relation("{ Y[i] -> M[j] : i <= j <= i + 2 }").restrict(outputs)
    solution(
        (work(4, three_points), three_points.range().count()),
        "Each of the two tiles computes 6 values. Only 10 are different, so 2 are repeated: "
        "`M[4]` and `M[5]`.",
    )


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    **Exercise.** Back to two values per output. What is the smallest tile size among 1, 2, 4
    and 8 that repeats at most 2 values?
    """)


@app.cell(hide_code=True)
def _(needs, solution, work):
    solution(
        next(
            size
            for size in (1, 2, 4, 8)
            if work(size, needs) - needs.range().count() <= 2
        ),
        "4. It computes 10 values and repeats one. Tiles of size 2 compute 12 and repeat three.",
    )


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Data on several devices

    Now each device holds a part of an array `x` and computes the results for its part. The
    result `F[i]` needs `x[i-1]`, `x[i]` and `x[i+1]`.
    """)


@app.cell
def _(ic, show):
    stencil = ic.Relation("{ F[i] -> x[j] : i - 1 <= j <= i + 1 and 0 <= i,j < 8 }")
    computes = ic.Relation("{ Device[floor(i/4)] -> F[i] : 0 <= i < 8 }")
    owns = ic.Relation("{ Device[floor(i/4)] -> x[i] : 0 <= i < 8 }")
    missing = computes.then(stencil) - owns
    show(missing.pairs())
    return computes, missing, owns


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    `computes.then(stencil)` contains everything a device needs. Without the elements that it
    owns, the missing ones are left. Device 0 needs `x[4]`, and device 1 needs `x[3]`.

    `missing.then(owns.T)` relates each device to the owner of its missing elements. Each
    pair stands for a message from the second device to the first.
    """)


@app.cell
def _(missing, owns, show):
    show(missing.then(owns.T).pairs())


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    **Exercise.** `F[i]` now needs all elements from `x[i-2]` to `x[i+2]`. Which elements are
    missing on each device?
    """)


@app.cell(hide_code=True)
def _(computes, ic, owns, solution):
    wide = ic.Relation("{ F[i] -> x[j] : i - 2 <= j <= i + 2 and 0 <= i,j < 8 }")
    solution(
        (computes.then(wide) - owns).pairs(),
        "Two elements per device. The width of the exchanged border is the reach of the stencil.",
    )


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    A wider border can save messages. If a device receives two elements per side, it can
    compute two steps of a 3-point stencil before the next exchange. It repeats some work of
    its neighbour, as the tiles above do.

    ## Chains of unknown length

    A footprint over many stages needs a closure. Here each sum reads the sum before it, and
    every second one also reads an input.

    ```c
    Sum[i] = Sum[i-1] + (i % 2 == 0 ? x[i] : 0);
    ```

    `Demand` follows the reads backwards from the instances that we ask for.
    """)


@app.cell
def _(ic, show):
    everything = ic.Set("{ Sum[i] : 0 <= i < 8; x[i] : 0 <= i < 8 }")
    sources = ic.Relation("{ Sum[i] -> Sum[i-1]; Sum[i] -> x[i] : i % 2 = 0 }")
    demand = ic.Demand(everything, sources)
    exact = demand.solve(ic.Set("{ Sum[3] }"))
    show((exact.is_exact, exact.points.points()))
    return (demand,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    `Sum[3]` needs the earlier sums, `x[0]` and `x[2]`.

    The search can be too expensive. `budget` limits the work. Icosa then returns a set that
    contains all necessary points and possibly more. With a budget of 0, it does not follow
    the chain at all:
    """)


@app.cell
def _(demand, ic, show):
    rough = demand.solve(ic.Set("{ Sum[3] }"), budget=0)
    show((rough.is_exact, rough.points.simplify()))


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    This answer is still useful. It is safe to skip the points that are missing in it, here
    the inputs with an odd index.

    ## Time and memory together

    There is often no single best solution. A solution is worth considering if no other one is
    at least as good in every respect and better in one. These solutions form the **Pareto
    frontier**.

    For each tile size, we compare the number of computed values with the number of values that
    one tile has to store.
    """)


@app.cell
def _(ic, needs, show, tile_footprints, work):
    def costs(size):
        footprints = tile_footprints(size, needs)
        stored = footprints.image(ic.Set("{ Tile[0] }")).count()
        return work(size, needs), stored

    tiles = {size: costs(size) for size in (1, 2, 3, 4, 5, 8)}
    show(tiles)
    return (tiles,)


@app.cell
def _(show, tiles):
    def is_beaten(cost):
        return any(
            other != cost and other[0] <= cost[0] and other[1] <= cost[1]
            for other in tiles.values()
        )

    show([size for size, cost in tiles.items() if not is_beaten(cost)])


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    Tiles of size 5 compute as many values as tiles of size 4 but store more, so we never use
    them. Which of the other sizes is best depends on how expensive memory is.
    """)


@app.cell(hide_code=True)
def _(navigation):
    navigation(11)


if __name__ == "__main__":
    app.run()
