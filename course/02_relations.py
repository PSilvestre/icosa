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
    # 2. Relations

    A **relation** is a set of pairs. Each pair leads from a source point to a target
    point. Relations describe which memory a program uses, in which
    order its steps run, and which step needs the result of another one.

    ## Pairs

    Write the source, an arrow and the target. The formula can use the coordinates of both.
    """)


@app.cell
def _(show):
    import icosa as ic

    show()
    return (ic,)


@app.cell
def _(ic, show):
    smaller = ic.Relation("{ A[i] -> B[j] : 0 <= j <= i < 3 }")
    show(smaller.pairs())
    return (smaller,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    `A[2]` has three targets and `A[0]` has one. `domain()` returns every point that has a
    target, and `range()` returns all targets.
    """)


@app.cell
def _(show, smaller):
    show((smaller.domain().points(), smaller.range().points()))


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    A target can also be computed from the source. This relation has one pair for every
    integer `i`. When Icosa prints it, it names the target coordinate `u` and states its
    value in the formula.
    """)


@app.cell
def _(ic, show):
    double = ic.Relation("{ A[i] -> B[2i] }")
    show(double)
    return (double,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    `restrict` keeps the pairs whose source lies in a set. A second set does the same for
    the targets.
    """)


@app.cell
def _(double, ic, show):
    show(double.restrict(ic.Set("{ A[i] : 0 <= i < 3 }")).pairs())


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    The operations `|`, `&`, `-`, `<=`, `==` and `is_empty()` work on relations too.
    `pairs()` takes the place of `points()`.
    """)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Image and preimage

    `image` returns the targets of a set of sources. `preimage` returns the sources of a
    set of targets.
    """)


@app.cell
def _(ic, show, smaller):
    show(smaller.image(ic.Set("{ A[2] }")).points())


@app.cell
def _(ic, show, smaller):
    show(smaller.preimage(ic.Set("{ B[1] }")).points())


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    `T` reverses every pair, so the image of `smaller.T` is the preimage of `smaller`.
    """)


@app.cell
def _(show, smaller):
    show(smaller.T.pairs())


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    If the source and the target lie in the same space, `plot` can draw the pairs as
    arrows between the points of a set.
    """)


@app.cell
def _(ic, show):
    grid = ic.Set("{ A[i,j] : 0 <= i,j < 4 }")
    right = ic.Relation("{ A[i,j] -> A[i+1,j] }").restrict(grid, grid)
    show(grid.plot(arrows={"right": right}))
    return grid, right


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    **Exercise.** Relate each point of `grid` to its lower neighbour and plot the relation.
    Which points have no target?
    """)


@app.cell(hide_code=True)
def _(grid, ic, solution):
    down = ic.Relation("{ A[i,j] -> A[i,j-1] }").restrict(grid, grid)
    solution(
        grid.plot(arrows={"down": down}),
        "The points with `j = 0`. Their lower neighbour lies outside of `grid`, and the "
        "second argument of `restrict` removes the pair. `grid - down.domain()` finds them.",
    )


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Composition

    `a.then(b)` applies `a` first and `b` second. It links `x` to `z` if there is a `y`
    such that `a` links `x` to `y` and `b` links `y` to `z`.
    """)


@app.cell
def _(double, ic, show):
    increment = ic.Relation("{ B[i] -> C[i+1] }")
    show(double.then(increment))


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    The target of `a` and the source of `b` must be in the same space. If
    the spaces differ, the result is empty. `increment.then(double)` is an example.

    **Exercise.** Build the relation that goes two steps to the right in `grid` from
    `right`. How many pairs does it have?
    """)


@app.cell(hide_code=True)
def _(right, solution):
    two_right = right.then(right)
    solution(
        len(two_right.pairs()),
        "Each of the four rows has two such pairs: from `i = 0` to 2 and from 1 to 3.",
    )


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    **Exercise.** `line` contains the integers from 0 to 5 without 2. Compose `A[i] ->
    A[i+1]` with itself. Restrict it to `line` before the composition, then after it. Why do
    the results differ?
    """)


@app.cell(hide_code=True)
def _(ic, solution):
    line = ic.Set("{ A[i] : 0 <= i < 6 and i != 2 }")
    successor = ic.Relation("{ A[i] -> A[i+1] }")
    inside = successor.restrict(line, line)
    solution(
        (
            inside.then(inside).pairs(),
            successor.then(successor).restrict(line, line).pairs(),
        ),
        "The path from 1 to 3 goes through 2. If every step must stay in `line`, this path is "
        "not possible. If only the ends must lie in `line`, it is.",
    )


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Points with the same target

    `a.then(a.T)` goes to a target and back. It links all sources that share a target.
    Here two neighbouring points share a cell.
    """)


@app.cell
def _(ic, show):
    cell = ic.Relation("{ A[i] -> Cell[floor(i/2)] : 0 <= i < 4 }")
    show(cell.then(cell.T).pairs())


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    Every point is linked to itself, and every other pair appears in both directions.
    *Dependences* uses this step to find instances that access the same memory.

    ## Lexicographic order

    Tuples of integers are ordered like words in a dictionary. The first coordinate in
    which they differ decides: `[1,9]` comes before `[2,0]`, and `[2,0]` before `[2,1]`.

    Give every point a tuple with a relation. `a.lex_less_than(b)` links `x` to `y` if the
    tuple of `x` in `a` comes before the tuple of `y` in `b`.
    """)


@app.cell
def _(grid, ic, show):
    position = ic.Relation("{ A[i,j] -> [i,j] }").restrict(grid)
    before = position.lex_less_than(position)
    show(before.image(ic.Set("{ A[2,2] }")).points())
    return (before,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    `A[2,3]` has the same `i` and a larger `j`. All points with `i = 3` come later too,
    whatever their `j` is.

    **Exercise.** Two points of `grid` lie on the same diagonal if `i + j` is equal. Link
    each point to all points on its diagonal that come later in `before`. Plot the relation.
    """)


@app.cell(hide_code=True)
def _(before, grid, ic, solution):
    diagonal = ic.Relation("{ A[i,j] -> Diagonal[i+j] }").restrict(grid)
    same_diagonal = diagonal.then(diagonal.T) & before
    solution(
        grid.plot(arrows={"later": same_diagonal}),
        "`diagonal.then(diagonal.T)` links all points with the same `i + j`. The "
        "intersection with `before` keeps one direction and removes the pairs of a point "
        "with itself.",
    )


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Closure

    The **closure** of a relation contains the pairs that one or more steps can reach.
    """)


@app.cell
def _(ic, show):
    step = ic.Relation("{ A[i] -> A[i+1] }")
    closure = step.closure()
    show(closure.relation)
    return (closure,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    One or more steps of `A[i] -> A[i+1]` reach every larger integer.

    The closure of some relations cannot be written with a Presburger formula, and for
    others the search takes too long. Icosa then returns a relation that contains all
    correct pairs and possibly more. `is_exact` tells whether the result is known to be
    exact.
    """)


@app.cell
def _(closure, ic, show):
    doubling = ic.Relation("{ A[i] -> A[2i] }").closure()
    show((closure.is_exact, doubling.is_exact, doubling.relation))


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    The exact answer would need powers of 2. This result only says that the target is even.
    If a pair is missing from it, no sequence of steps leads there.

    **Exercise.** Can steps of `A[i] -> A[i+2]` lead from `A[0]` to `A[7]`? Find the answer
    with `closure`.
    """)


@app.cell(hide_code=True)
def _(ic, solution):
    by_two = ic.Relation("{ A[i] -> A[i+2] }").closure()
    wanted = ic.Relation("{ A[0] -> A[7] }")
    solution(
        (by_two.is_exact, wanted <= by_two.relation),
        "No. Every step keeps `i` even or odd. The closure is exact, so the missing pair is a proof.",
    )


@app.cell(hide_code=True)
def _(navigation):
    navigation(2)


if __name__ == "__main__":
    app.run()
