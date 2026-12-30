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
    # 5. Loop transformations

    A loop transformation changes the schedule of a program. The domain and the accesses
    stay the same. It is legal if it violates no dependence.

    We start with the polynomial product and its dependences.
    """)


@app.cell
def _(show):
    import icosa as ic

    show()
    return (ic,)


@app.cell
def _(ic, show):
    domain = ic.Set("{ S[i] : 0 <= i <= 6; T[i,j] : 0 <= i,j <= 3 }")
    schedule = ic.Relation("{ S[i] -> [0,i,0]; T[i,j] -> [1,i,j] }").restrict(domain)
    facts = ic.Accesses(
        must_writes=ic.Relation("{ S[i] -> Z[i]; T[i,j] -> Z[i+j] }").restrict(domain),
        reads=ic.Relation(
            "{ T[i,j] -> Z[i+j]; T[i,j] -> A[i]; T[i,j] -> B[j] }"
        ).restrict(domain),
        entry=ic.Set("{ A[i] : 0 <= i <= 3; B[i] : 0 <= i <= 3 }"),
        exit=ic.Set("{ Z[i] : 0 <= i <= 6 }"),
    ).analyze(domain, ic.Times(schedule))
    dependences = facts.raw | facts.war | facts.waw
    problem = facts.problem()
    show()
    return dependences, domain, problem, schedule


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Distances

    The **distance** of a dependence is the time of its target minus the time of its
    source. A set of distances is much shorter than a list of pairs.
    """)


@app.cell
def _(dependences, schedule, show):
    def distances(schedule):
        pairs = schedule.T.then(dependences).then(schedule)
        return [distance for _, distance in pairs.deltas().points()]

    show(distances(schedule))
    return (distances,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    `schedule.T.then(dependences).then(schedule)` replaces both ends of each dependence by
    their times. `deltas` subtracts them.

    The distance `[0, 1, -1]` belongs to the dependences from `T` to `T`: one step forward
    in `i` and one step back in `j`. The distances that start with 1 lead from `S` to `T`.

    **A schedule is legal if every distance has a nonzero entry and the first one is
    positive.** Then every target runs later than its source.

    ## Reversal and interchange

    **Reversal** runs a loop backwards. Its variable gets a minus sign. Reversal alone
    rarely helps, but it can make another transformation legal. *Tiling* below uses it.
    """)


@app.cell
def _(distances, domain, ic, show):
    reversed_j = ic.Relation("{ S[i] -> [0,i,0]; T[i,j] -> [1,i,-j] }").restrict(domain)
    show(distances(reversed_j))
    return (reversed_j,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    The distance `[0, 1, -1]` has become `[0, 1, 1]`. Its first nonzero entry is still
    positive, so this reversal is legal.

    **Interchange** exchanges two loops.
    """)


@app.cell
def _(distances, domain, ic, show):
    interchanged = ic.Relation("{ S[i] -> [0,i,0]; T[i,j] -> [1,j,i] }").restrict(
        domain
    )
    show(distances(interchanged))
    return (interchanged,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    The distance is now `[0, -1, 1]`, so the interchange is rejected.

    `Schedule.from_map` makes the same check and raises `Violation` if the map is not legal.
    It also needs a different time for every instance. `reject` runs an action and returns
    the error message if the action is illegal.
    """)


@app.cell
def _(ic, interchanged, problem, show):
    def reject(action):
        try:
            action()
        except ic.Violation as error:
            return str(error)

    show(reject(lambda: ic.Schedule.from_map(problem, interchanged)))
    return (reject,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    The addition of two matrices has no dependences, so every order is legal.

    ```c
    for (i = 0; i < 4; ++i)
        for (j = 0; j < 4; ++j)
    M:      C[i][j] = X[i][j] + Y[i][j];
    ```

    Interchange decides which index changes fastest. Here it makes `i` change fastest. C
    stores a matrix row by row, so this order is usually slower. If a program already runs
    `j` in the outer loop, an interchange usually makes it faster.
    """)


@app.cell
def _(ic, show):
    matrix = ic.Set("{ M[i,j] : 0 <= i,j < 4 }")
    addition = ic.Problem(matrix, [])
    by_column = ic.Relation("{ M[i,j] -> [j,i] }").restrict(matrix)
    show(ic.Schedule.from_map(addition, by_column).loops())
    return addition, matrix


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Fusion and fission

    **Fusion** puts two loops into one. Instances that use the same data then run closer
    together, so the data is more often still in the cache. Here `S[i]` and the products
    with the same `i` share the outer loop.
    """)


@app.cell
def _(distances, domain, ic, show):
    fused_rows = ic.Relation("{ S[i] -> [i,0,0]; T[i,j] -> [i,1,j] }").restrict(domain)
    show(distances(fused_rows))


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    Some distances start with a negative number. For example, `T[0,3]` adds to `Z[3]` in
    iteration 0, but `S[3]` sets it to zero in iteration 3.

    `S[k]` must run before all products with `i + j = k`. So let iteration `k` contain
    `S[k]` and the products on diagonal `k`.
    """)


@app.cell
def _(distances, domain, ic, show):
    fused_diagonals = ic.Relation("{ S[i] -> [i,0,0]; T[i,j] -> [i+j,1,i] }").restrict(
        domain
    )
    show(distances(fused_diagonals))
    return (fused_diagonals,)


@app.cell
def _(fused_diagonals, ic, problem, show):
    fused = ic.Schedule.from_map(problem, fused_diagonals)
    show(fused.loops())
    return (fused,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    Every distance starts with 0. No dependence connects two iterations of the outer loop,
    so it is a parallel loop: each iteration computes one element of `Z`.

    `is_parallel(level)` checks this. Level 0 is the first coordinate of the time.
    """)


@app.cell
def _(fused, show):
    show([fused.is_parallel(level) for level in range(3)])


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    **Fission** is the opposite of fusion. It splits a loop, so that all instances of the
    first statement run before all instances of the second. Give each statement its own
    first coordinate. This helps when only one of the statements can run in parallel.
    """)


@app.cell
def _(domain, ic, problem, show):
    split_diagonals = ic.Relation("{ S[i] -> [0,i,0]; T[i,j] -> [1,i+j,i] }").restrict(
        domain
    )
    show(ic.Schedule.from_map(problem, split_diagonals).loops())
    return (split_diagonals,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    This fission is legal. *Dependences* contains one that is not, because it violates anti
    dependences.

    ## Skewing

    In this program each element needs its left and its lower neighbour.

    ```c
    for (i = 0; i < 4; ++i)
        for (j = 0; j < 4; ++j)
    G:      x[i][j] = f(x[i-1][j], x[i][j-1]);
    ```

    The code leaves out the border. Neighbours outside the grid are inputs.
    """)


@app.cell
def _(ic, show):
    grid = ic.Set("{ G[i,j] : 0 <= i,j < 4 }")
    neighbours = ic.Relation("{ G[i,j] -> G[i+1,j]; G[i,j] -> G[i,j+1] }").restrict(
        grid, grid
    )
    stencil = ic.Problem(grid, neighbours)
    show(grid.plot(arrows={"flow": neighbours}))
    return grid, neighbours, stencil


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    The distances are `[1, 0]` and `[0, 1]`. A loop **carries** a dependence if it is the
    first one with a nonzero distance. Here the outer loop carries the first dependence
    and the inner loop the second one, so neither loop is parallel.

    **Skewing** adds one loop variable to another: `[i,j]` becomes `[i,i+j]`. This alone
    does not change the order. After an interchange the time is `[i+j,i]`, and the outer
    loop runs over the diagonals `i + j`. This can make the inner loop parallel.
    """)


@app.cell
def _(grid, ic, show, stencil):
    skewed = ic.Relation("{ G[i,j] -> [i+j,i] }").restrict(grid)
    show(ic.Schedule.from_map(stencil, skewed).loops())
    return (skewed,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    We can draw the dependences between the new times. The first coordinate runs to the
    right.
    """)


@app.cell
def _(neighbours, show, skewed):
    new_times = skewed.T.then(neighbours).then(skewed)
    show(skewed.range().plot(arrows={"flow": new_times}))


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    Every arrow goes one step to the right, so the outer loop carries both dependences. The
    points in one column do not depend on each other, and the inner loop is parallel.
    """)


@app.cell
def _(ic, show, skewed, stencil):
    wavefront = ic.Schedule.from_map(stencil, skewed)
    show([wavefront.is_parallel(level) for level in range(2)])


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    **Exercise.** Which of these schedules are legal for `stencil`? Compute the new
    distances by hand first: `[j,i]`, `[-i,j]`, `[i-j,i]`.
    """)


@app.cell(hide_code=True)
def _(ic, reject, solution, stencil):
    def legal(problem, times):
        schedule = ic.Relation(f"{{ G[i,j] -> {times} }}").restrict(problem.domain)
        return reject(lambda: ic.Schedule.from_map(problem, schedule)) is None

    solution(
        [legal(stencil, times) for times in ("[j,i]", "[-i,j]", "[i-j,i]")],
        "Only the first one. `[j,i]` gives the distances `[0,1]` and `[1,0]`. `[-i,j]` gives "
        "`[-1,0]` for the first dependence, and `[i-j,i]` gives `[-1,0]` for the second.",
    )


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    **Exercise.** This program needs its upper left neighbour instead of the left one.

    ```c
    G:      x[i][j] = f(x[i-1][j+1], x[i][j-1]);
    ```

    Try the schedules `[a*i + j, i]`. What is the smallest `a` that makes the inner loop
    parallel?
    """)


@app.cell(hide_code=True)
def _(grid, ic, solution):
    def inner_is_parallel(a):
        pairs = ic.Relation("{ G[i,j] -> G[i+1,j-1]; G[i,j] -> G[i,j+1] }")
        leaning = ic.Problem(grid, pairs.restrict(grid, grid))
        schedule = ic.Relation(f"{{ G[i,j] -> [{a}i+j,i] }}").restrict(grid)
        return ic.Schedule.from_map(leaning, schedule).is_parallel(1)

    solution(
        [inner_is_parallel(a) for a in (1, 2)],
        "The answer is 2. The distances are `[1,-1]` and `[0,1]`. The new distances start "
        "with `a - 1` and with 1. The outer loop carries both only if `a - 1` is positive.",
    )


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Tiling

    **Strip-mining** splits a loop into blocks. An outer loop runs over the blocks and an
    inner loop over the iterations of one block. The order does not change, so
    strip-mining is always legal.
    """)


@app.cell
def _(ic, show):
    row = ic.Set("{ R[i] : 0 <= i < 10 }")
    blocks = ic.Relation("{ R[i] -> [floor(i/4), i] }").restrict(row)
    show(ic.Schedule.from_map(ic.Problem(row, []), blocks).loops())


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    **Tiling** strip-mines several loops and moves the block loops to the outside. The
    program then finishes one small block of the domain, a **tile**, before it starts the
    next one. Large programs use tiles whose data fits in the cache.

    `Edit.tile` changes an existing schedule. It takes one block size per level.
    """)


@app.cell
def _(addition, ic, matrix, show):
    by_row = ic.Relation("{ M[i,j] -> [i,j] }").restrict(matrix)
    tiled_addition = ic.Schedule.from_map(addition, by_row).edit([ic.Edit.tile([2, 2])])
    show(tiled_addition.loops())
    return by_row, tiled_addition


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    The two outer loops run over the tiles, and the two inner loops over the points of one
    tile. The arrows lead from each instance to the next one. `map()` returns the schedule
    as a relation. `before.then(before)` contains the pairs with another instance in
    between. Without them, only neighbours in time are left.
    """)


@app.cell
def _(matrix, show, tiled_addition):
    def next_instance(schedule):
        before = schedule.map().lex_less_than(schedule.map())
        return before - before.then(before)

    show(matrix.plot(arrows={"next": next_instance(tiled_addition)}))
    return (next_instance,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    Now we tile the two loops of `T` in the polynomial product. The first level only
    separates `S` from `T`, so it gets the size 1.
    """)


@app.cell
def _(ic, problem, reject, schedule, show):
    original = ic.Schedule.from_map(problem, schedule)
    show(reject(lambda: original.edit([ic.Edit.tile([1, 2, 2])])))
    return (original,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    `T[0,2]` is in the second tile and `T[1,1]` in the first one, but `T[1,1]` needs the
    result of `T[0,2]`. The reason is the distance `[0, 1, -1]`: a dependence that goes
    back in `j` can lead to an earlier tile.

    After the reversal of `j` the distance between products is `[0, 1, 1]`, so no dependence
    goes back in `i` or `j`. The first level already orders `S` before `T`, and its size 1
    keeps it that way.
    """)


@app.cell
def _(ic, problem, reversed_j, show):
    reversal = ic.Schedule.from_map(problem, reversed_j)
    tiled = reversal.edit([ic.Edit.tile([1, 2, 2])])
    show(tiled.loops())
    return reversal, tiled


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    `t1` and `t2` count the tiles of `T`. `j` runs backwards, so Icosa counts `t5` upwards
    and computes `x1 = -t5`. The loop of `S` is cut into blocks too, because `S` and `T`
    share the levels.
    """)


@app.cell
def _(ic, next_instance, show, tiled):
    products = ic.Set("{ T[i,j] : 0 <= i,j <= 3 }")
    between_products = next_instance(tiled).restrict(products, products)
    show(products.plot(arrows={"next": between_products}))
    return (products,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    **Exercise.** Can we tile the schedule `split_diagonals` with `[1, 2, 2]`? Its times for
    `T` are `[1, i+j, i]`.
    """)


@app.cell(hide_code=True)
def _(ic, problem, reject, solution, split_diagonals):
    diagonal_order = ic.Schedule.from_map(problem, split_diagonals)
    solution(
        reject(lambda: diagonal_order.edit([ic.Edit.tile([1, 2, 2])])) is None,
        "Yes. The step `[1,-1]` changes `i + j` by 0 and `i` by 1. The distance is "
        "`[0, 0, 1]`, which has no negative entry.",
    )


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Bands

    A **band** is a group of consecutive loops. It is **permutable** if no dependence has a
    negative distance in any of its loops. Pairs that an outer loop has already ordered do
    not count. The loops of a permutable band can be interchanged and tiled.

    `bands()` shows the bands of a schedule.
    """)


@app.cell
def _(reversal, show):
    show(reversal.bands())


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    Icosa sees a single band with all three levels. It is not permutable, because the first
    level must stay outside. `split_band([], 0, 1)` cuts the first band at the root of
    the schedule (`[]`) after its first level.
    """)


@app.cell
def _(ic, original, reversal, show):
    def inner_band(schedule):
        split = schedule.rewrite([ic.Rewrite.split_band([], 0, 1)])
        return split.bands()[1]

    show((inner_band(original).permutable, inner_band(reversal).permutable))


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    The two loops of `T` form a permutable band only after the reversal. `coincident` in the
    output of `bands()` lists for each loop whether it is parallel.

    ## Schedule trees

    In the tiled product, the loop of `S` was cut into blocks as well. A **schedule tree**
    avoids this. It is a schedule with branches, and each branch holds a group of instances,
    here one statement. `Edit.split` creates the branches and runs them one after the other.
    `path` finds a branch, and an edit with this path changes only that branch.
    """)


@app.cell
def _(ic, products, reversal, show):
    zeros = ic.Set("{ S[i] : 0 <= i <= 6 }")
    branches = reversal.edit([ic.Edit.split([zeros, products])])
    only_products = branches.edit([ic.Edit.tile([1, 2, 2], path=branches.path("T"))])
    show(only_products.loops())
    return (zeros,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    The loop of `S` is whole again.

    With `unordered=True` the branches have no order, so different workers can run them at
    the same time. Icosa refuses this for `S` and `T`:
    """)


@app.cell
def _(ic, products, reject, reversal, show, zeros):
    show(
        reject(
            lambda: reversal.edit([ic.Edit.split([zeros, products], unordered=True)])
        )
    )


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    `guarantees` tells whether a schedule always runs the first instance of each given pair
    earlier.

    **Exercise.** Split the matrix addition into the rows `i < 2` and `i >= 2` without an
    order. Is this legal? Does it still guarantee `M[0,0]` before `M[2,0]`?
    """)


@app.cell(hide_code=True)
def _(addition, by_row, ic, matrix, solution):
    upper = matrix & ic.Set("{ M[i,j] : i < 2 }")
    halves = ic.Schedule.from_map(addition, by_row).edit(
        [ic.Edit.split([upper, matrix - upper], unordered=True)]
    )
    solution(
        (
            halves.guarantees(ic.Relation("{ M[0,0] -> M[1,0] }")),
            halves.guarantees(ic.Relation("{ M[0,0] -> M[2,0] }")),
        ),
        "It is legal, because the addition has no dependences. The order inside a half stays: "
        "`M[0,0]` runs before `M[1,0]`. The order between the halves is gone.",
    )


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Summary

    | Transformation | New time | Edit |
    |:--|:--|:--|
    | Reversal | `[-i]` | |
    | Interchange | `[j,i]` | `Edit.interchange` |
    | Fusion | the same outer coordinate for both statements | |
    | Fission | a separate first coordinate per statement | `Edit.split` |
    | Skewing | `[i,i+j]`, here followed by an interchange to `[i+j,i]` | |
    | Strip-mining | `[floor(i/4), i]` | `Edit.strip` |
    | Tiling | `[floor(i/2), floor(j/2), i, j]` | `Edit.tile` |

    Icosa has no edits for unroll-and-jam or diamond tiling, and it does not split index
    sets automatically. *Scheduling a program* searches for a good schedule instead of
    building it by hand.
    """)


@app.cell(hide_code=True)
def _(navigation):
    navigation(5)


if __name__ == "__main__":
    app.run()
