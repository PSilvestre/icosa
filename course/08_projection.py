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
    # 8. Projection and bounds

    This notebook covers operations that remove coordinates, find the first and last points
    of a set, and replace a set by a simpler one. Code generation uses them to compute loop
    bounds.
    """)


@app.cell
def _(show):
    import icosa as ic

    show()
    return (ic,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Projection

    `project(axis)` removes one coordinate. A point stays in the result if there **exists**
    a value of the removed coordinate for which the point was in the set. Axis 1 is `j`.
    """)


@app.cell
def _(ic, show):
    triangle = ic.Set("[N] -> { A[i,j] : 0 <= i <= j < N }")
    show((triangle.project(0), triangle.project(1)))
    return (triangle,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    `project(0)` keeps the old `j`, and `project(1)` keeps `i`. Icosa names the remaining
    coordinate `i` in both cases. Here the two results are equal.

    In a loop nest with `i` outside, `project(1)` gives the bounds of the loop over `i`.

    A projection can have gaps, because the removed coordinate must be an integer.
    """)


@app.cell
def _(ic, show):
    doubles = ic.Set("{ A[i,j] : i = 2j and 0 <= j < 4 }")
    show(doubles.project(1))


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    The domain of a relation is a projection too: it contains the sources for which a target
    exists.

    **Exercise.** Which points of `triangle` have a right neighbour `A[i+1,j]` in the
    triangle?
    """)


@app.cell(hide_code=True)
def _(ic, solution, triangle):
    to_the_right = ic.Relation("{ A[i,j] -> A[i+1,j] }").restrict(triangle, triangle)
    solution(
        to_the_right.domain().simplify(),
        "All points with `i < j`. The points on the diagonal `i = j` are the last ones of "
        "their row.",
    )


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## For all

    There is no operation for "for **all** `j`". Look for counterexamples instead: a
    statement holds for all `j` if no `j` exists for which it is wrong.

    Which columns of this set are complete? A column contains the points with the same `i`.
    """)


@app.cell
def _(ic, show):
    square = ic.Set("{ A[i,j] : 0 <= i,j < 4 }")
    marked = square - ic.Set("{ A[2,1]; A[0,3] }")
    show(marked.plot())
    return marked, square


@app.cell
def _(marked, show, square):
    incomplete = (square - marked).project(1)
    show((square.project(1) - incomplete).points())


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    `square - marked` contains the missing points. Its projection contains the columns that
    miss at least one point. The other columns are complete.

    **Exercise.** Do these two loops write all elements of `X[0]` to `X[N-1]`? Find the
    missing elements for every `N >= 4`.

    ```c
    for (i = 0; i < 3; ++i)      P:  X[i] = 0;
    for (i = 4; i < N; ++i)      Q:  X[i] = 1;
    ```
    """)


@app.cell(hide_code=True)
def _(ic, solution):
    written = ic.Relation(
        "[N] -> { P[i] -> X[i] : 0 <= i < 3; Q[i] -> X[i] : 4 <= i < N }"
    )
    array = ic.Set("[N] -> { X[i] : 0 <= i < N and N >= 4 }")
    solution(
        (array - written.range()).simplify(),
        "No. `X[3]` is missing, for every `N`.",
    )


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## First and last points

    `lex_min` returns the first point in lexicographic order. On a set, it needs a fixed
    size.
    """)


@app.cell
def _(ic, show):
    show(ic.Set("{ A[i,j] : 0 <= i,j < 4 and i + j >= 2 }").lex_min())


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    On a relation, `lex_min` and `lex_max` keep the first or the last target of every
    source. This also works with parameters.
    """)


@app.cell
def _(ic, show):
    column = ic.Relation("[N] -> { Column[i] -> [j] : 0 <= i <= j < N }")
    show(column.lex_max().simplify())


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    The last `j` is `N - 1` for every `i`.

    The last write before a read is a `lex_max`. In *Dependences*, `analyze` finds these
    writes. Now we compute them ourselves for the polynomial product.
    """)


@app.cell
def _(ic, show):
    domain = ic.Set("{ S[i] : 0 <= i <= 6; T[i,j] : 0 <= i,j <= 3 }")
    schedule = ic.Relation("{ S[i] -> [0,i,0]; T[i,j] -> [1,i,j] }").restrict(domain)
    writes = ic.Relation("{ S[i] -> Z[i]; T[i,j] -> Z[i+j] }").restrict(domain)
    reads = ic.Relation("{ T[i,j] -> Z[i+j] }").restrict(domain)

    earlier_writes = writes.then(reads.T) & schedule.lex_less_than(schedule)
    times = earlier_writes.T.then(schedule)
    last_write = times.lex_max().then(schedule.T).T
    facts = ic.Accesses(must_writes=writes, reads=reads).analyze(
        domain, ic.Times(schedule)
    )
    show(last_write == facts.raw)
    return (schedule,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    `earlier_writes` leads from every write to the later reads of the same element. Its
    reverse leads from a read to the earlier writes. `times` goes from a read to the times
    of these writes. `lex_max` keeps the latest time, and `schedule.T` turns it back into an
    instance.

    **Exercise.** Which instance is the last one that reads `A[i]`? The instance `T[i,j]`
    reads it.
    """)


@app.cell(hide_code=True)
def _(ic, schedule, solution):
    users = ic.Relation("{ A[i] -> T[i,j] : 0 <= i,j <= 3 }")
    product_times = schedule.restrict(users.range())
    solution(
        users.then(product_times).lex_max().then(product_times.T).simplify(),
        "`T[i,3]`, the last iteration of the inner loop. After it, `A[i]` is not needed any more.",
    )


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Bounds

    `bounds(axis)` returns the smallest and the largest value of one coordinate. With
    parameters, call the result with their values.
    """)


@app.cell
def _(show, triangle):
    show([triangle.bounds(1)(N=n) for n in (0, 1, 4)])


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    For `N = 0` the set is empty and has no bounds.

    ## Simplifying with known facts

    Inside a loop, some conditions are always true. `gist` removes the conditions of a set
    that follow from another set, the **context**.
    """)


@app.cell
def _(ic, show):
    context = ic.Set("{ X[i] : 0 <= i <= 9 }")
    show(ic.Set("{ X[i] : 0 <= i < 4 }").gist(context))
    return (context,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    `0 <= i` is gone, because it holds everywhere in the context. The result is right only
    inside the context. Outside of it, points can be added: `X[-1]` satisfies `i < 4`.

    **Exercise.** A loop runs over `context` and contains the condition
    `0 <= i <= 9 and i % 2 = 0`. Which condition is left?
    """)


@app.cell(hide_code=True)
def _(context, ic, solution):
    solution(
        ic.Set("{ X[i] : 0 <= i <= 9 and i % 2 = 0 }").gist(context),
        "Only the test for even numbers. The loop already guarantees the bounds.",
    )


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Hulls

    A **hull** is a simpler set that contains the original one. `integer_hull` returns the
    integer points of the smallest convex polyhedron around the set.
    """)


@app.cell
def _(ic, show):
    fourths = ic.Set("{ A[i] : 0 <= i <= 8 and i % 4 = 0 }")
    show((fourths, fourths.integer_hull()))


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    The hull is a single range, but it has nine points instead of three. A hull is safe if
    additional points do no harm, for example when you reserve memory. It is not safe as an
    iteration domain, because instances would run that do not exist.

    `affine_hull` keeps only the equations that hold for all points. It shows which
    coordinates can be computed from others.
    """)


@app.cell
def _(ic, show):
    line = ic.Set("{ A[i,j] : j = 2i and 0 <= i < 5 }")
    show(line.affine_hull())


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    The bounds of `i` are gone. The equation says that `j` always follows from `i`, so one
    loop is enough to visit the set.

    **Exercise.** Which points does the integer hull of the three corners `A[0,0]`, `A[0,3]`
    and `A[3,0]` add?
    """)


@app.cell(hide_code=True)
def _(ic, solution):
    corners = ic.Set("{ A[0,0]; A[0,3]; A[3,0] }")
    solution(
        corners.integer_hull().plot(),
        "The other seven points of the triangle `i + j <= 3`. The hull has ten points.",
    )


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    The corners of a polyhedron need not be integers. `vertices` returns them as fractions.
    """)


@app.cell
def _(ic, show):
    region = ic.Set("{ A[i,j] : 0 <= i and 0 <= j and 2i + 3j <= 7 }")
    show([tuple(map(str, vertex.evaluate())) for vertex in region.vertices()])


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    The largest `i` in the polyhedron is 7/2, but the largest integer point has `i = 3`.
    This is why Icosa rounds the bounds of a loop.
    """)


@app.cell(hide_code=True)
def _(navigation):
    navigation(8)


if __name__ == "__main__":
    app.run()
