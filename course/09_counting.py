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
    # 9. Functions and counting

    Some relations are functions: every source has at most one target. This notebook shows
    how to test this, how to work with functions that consist of several cases, and how to
    count the points of a set for every size at once.
    """)


@app.cell
def _(show):
    import icosa as ic

    show()
    return (ic,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Functions

    A relation is **single-valued** if every source has at most one target. It is
    **injective** if no two sources share a target.
    """)


@app.cell
def _(ic, show):
    pairs_of_cells = ic.Relation("{ W[i] -> x[floor(i/2)] : 0 <= i < 8 }")
    show((pairs_of_cells.is_single_valued(), pairs_of_cells.is_injective()))


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    Every instance writes one element, but two instances share it. If the write relation of
    a loop is injective, its iterations never write the same location.

    A relation that is both has an inverse function, `T`. An example is the split of `i`
    into a block and a position in the block.
    """)


@app.cell
def _(ic, show):
    blocks = ic.Relation("{ A[i] -> B[floor(i/4), i % 4] : 0 <= i < 10 }")
    show((blocks.is_single_valued(), blocks.is_injective(), blocks.T.simplify()))


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    The inverse computes `u = 4*i + j`. Going there and back returns every point to itself:
    `blocks.then(blocks.T)` contains only pairs of equal points. `identity()` of a set
    contains exactly these pairs.

    **Exercise.** A program stores the element `(i,j)` of a 4 × 5 matrix at the position
    `4*i + j`. Is this correct?
    """)


@app.cell(hide_code=True)
def _(ic, solution):
    wrong = ic.Relation("{ M[i,j] -> x[4i+j] : 0 <= i < 4 and 0 <= j < 5 }")
    shared = wrong.then(wrong.T) - wrong.domain().identity()
    solution(
        (wrong.is_injective(), shared.image(ic.Set("{ M[0,4] }")).points()),
        "No. `M[0,4]` and `M[1,0]` get the same position. A row has 5 elements, so the position "
        "must be `5*i + j`.",
    )


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Functions with several cases

    `Piecewise` wraps a single-valued relation as a function. `min` and `max` compare two
    functions point by point.

    Suppose one method needs `2n` steps for an input of size `n`, and another one needs
    `n + 4` steps.
    """)


@app.cell
def _(ic, show):
    first = ic.Piecewise(ic.Relation("{ Input[n] -> [2n] : 1 <= n <= 8 }"))
    second = ic.Piecewise(ic.Relation("{ Input[n] -> [n+4] : 1 <= n <= 8 }"))
    show(first.min(second).graph.simplify())
    return (first,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    The result has two cases: `2n` for the sizes 1 to 4 and `n + 4` for the larger ones.
    `graph` is the function as a relation.

    The result exists only where both functions are defined. If one of them has no value for
    a size, this size is missing.

    **Exercise.** The second method works only for `n >= 4`. For which sizes does `min` have
    a result now?
    """)


@app.cell(hide_code=True)
def _(first, ic, solution):
    limited = ic.Piecewise(ic.Relation("{ Input[n] -> [n+4] : 4 <= n <= 8 }"))
    solution(
        first.min(limited).graph.domain().points(),
        "Only for 4 to 8. The first method still works for 1 to 3, but `min` drops these sizes.",
    )


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Counting points

    `cardinality` returns the number of points as a function of the parameters. It tells how
    many instances a loop runs or how many elements an array needs. The function is a
    polynomial, possibly with several cases.
    """)


@app.cell
def _(ic, show):
    triangle = ic.Set("[N] -> { A[i,j] : 0 <= i <= j < N }")
    size = triangle.cardinality()
    show([size(N=n) for n in range(6)])
    return size, triangle


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    We can derive the formula. Column `i` contains `j` from `i` to `N - 1`, which are `N -
    i` points. The sum over all columns is `N + (N-1) + ... + 1 = N*(N+1)/2`.
    """)


@app.cell
def _(show, size):
    show(all(size(N=n) == n * (n + 1) // 2 for n in range(50)))


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    Icosa does not enumerate the points to evaluate the function, so it also works for very
    large sizes.

    **Exercise.** Derive the number of iterations of this loop nest. Compare your formula
    with Icosa for the sizes 0 to 4.

    ```c
    for (i = 0; i < N; ++i)
        for (j = 0; j < N + i; ++j)
            ...
    ```
    """)


@app.cell(hide_code=True)
def _(ic, solution):
    trapezium = ic.Set(
        "[N] -> { A[i,j] : 0 <= i < N and 0 <= j < N + i }"
    ).cardinality()
    solution(
        [(trapezium(N=n), n * n + n * (n - 1) // 2) for n in range(5)],
        "Iteration `i` of the outer loop has `N + i` iterations inside. The sum is "
        "`N*N + (0 + 1 + ... + (N-1)) = N*N + N*(N-1)/2`.",
    )


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Counting with a step

    A step or a condition with `%` leads to rounding.
    """)


@app.cell
def _(ic, show):
    thirds = ic.Set("[N] -> { A[i] : 0 <= i < N and i % 3 = 0 }").cardinality()
    show([thirds(N=n) for n in range(10)])


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    The number grows by one after every third size. It is `floor((N+2)/3)`. A polynomial
    with such rounded terms is called a **quasi-polynomial**.

    **Exercise.** How many numbers `0 <= i < N` satisfy `i % 4 = 1`? Find a formula with
    `floor`.
    """)


@app.cell(hide_code=True)
def _(ic, solution):
    ones = ic.Set("[N] -> { A[i] : 0 <= i < N and i % 4 = 1 }").cardinality()
    solution(
        all(ones(N=n) == (n + 2) // 4 for n in range(50)),
        "`floor((N+2)/4)`. The first such number is 1, so the count becomes 1 at `N = 2`, and it "
        "grows again after every four sizes.",
    )


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Weighted sums

    `weighted` gives every point a weight and adds the weights. This computes the cost of a
    program whose instances take different times.
    """)


@app.cell
def _(ic, show, triangle):
    cost = triangle.weighted(ic.Relation("{ A[i,j] -> [2i+1] }"))
    show([cost(N=n) for n in range(6)])


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    For `N = 2` the points are `A[0,0]`, `A[0,1]` and `A[1,1]`. Their weights are 1, 1 and
    3, so the sum is 5.

    ## Asking for the size

    `above` answers the opposite question: for which sizes is the count larger than a limit?
    """)


@app.cell
def _(ic, show):
    two_loops = ic.Set("[N] -> { A[i] : 0 <= i < 2N }").cardinality()
    show(two_loops.above(10))


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    The result is a condition on `N`: from `N = 6` on, the loop runs more than 10 instances.
    The empty brackets show that the set has no coordinates.

    This works only if the count is linear in the parameters, possibly with rounding. For
    the triangle, the answer would need a square root, and `above` raises
    `NotImplementedError`.

    **Exercise.** Two programs compute the same result. One runs `3N` instances. The other
    one runs a triangle with `N*(N+1)/2` instances. From which size on is the first one
    better?
    """)


@app.cell(hide_code=True)
def _(ic, size, solution):
    straight = ic.Set("[N] -> { A[i] : 0 <= i < 3N }").cardinality()
    solution(
        next(n for n in range(1, 20) if straight(N=n) < size(N=n)),
        "From `N = 6` on. Both run 15 instances for `N = 5`, because `3*5 = 5*6/2`.",
    )


@app.cell(hide_code=True)
def _(navigation):
    navigation(9)


if __name__ == "__main__":
    app.run()
