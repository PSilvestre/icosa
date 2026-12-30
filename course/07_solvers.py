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
    # 7. Inside the scheduler

    A scheduler builds the time of an instance one entry at a time. An entry is an affine
    formula of the loop variables, for example `2*i + j`. We call it a **row**. The
    scheduler has to find the coefficients.

    This notebook shows how the conditions for the coefficients arise, and how two
    algorithms choose between the remaining solutions.
    """)


@app.cell
def _(show):
    import icosa as ic

    show()
    return (ic,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Conditions for a row

    In this program all instances of `R` read the value that `W` writes.

    ```c
    W:  s = f();
    for (i = 0; i <= 6; ++i)
        for (j = 0; j <= i; ++j)
    R:      x[i][j] = g(s, i, j);
    ```

    Let `W` run at time 0 and `R[i,j]` at time `6 + a*i + b*j`. We fix the constant to 6,
    the largest value of `i`, so that only `a` and `b` are unknown. The distance of a
    dependence is the time of the reader minus the time of the writer. It must not be
    negative. A distance of zero is allowed, because a later row can still order the two
    instances.

    `too_early` returns all reads with a negative distance.
    """)


@app.cell
def _(ic, show):
    readers = ic.Set("{ R[i,j] : 0 <= j <= i <= 6 }")

    def too_early(a, b):
        distance = ic.Relation(f"{{ R[i,j] -> D[6 + {a}i + {b}j] }}").restrict(readers)
        return distance.preimage(ic.Set("{ D[t] : t < 0 }"))

    show(too_early(0, -2).points())
    return (too_early,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    The row `a = 0`, `b = -2` is wrong, because six instances would read `s` before it is
    written.

    Each of the 28 instances gives one condition for `a` and `b`. For a loop up to `N` the
    number of conditions is unknown. We need a way to describe all of them at once.

    ## Farkas' lemma

    The domain of `R` is given by three inequalities:

    $$6 - i \ge 0 \qquad i - j \ge 0 \qquad j \ge 0$$

    Suppose we can write the distance as a sum of them, with three **multipliers** that are
    not negative:

    $$6 + a\,i + b\,j = u\,(6 - i) + v\,(i - j) + w\,j \qquad u, v, w \ge 0$$

    Then no term on the right is negative in the domain, so the distance is not negative
    either.

    **Farkas' lemma** says that this always works: an affine expression is non-negative on a
    non-empty polyhedron if and only if it is such a sum, plus a constant that is not
    negative. We can leave out this constant here, because the sum of the three left sides
    is already a constant: $(6 - i) + (i - j) + j = 6$.

    Both sides must have the same constant and the same coefficients:

    | Term | Equation | Multiplier |
    |:--|:--|:--|
    | constant | $6 = 6u$ | $u = 1$ |
    | $i$ | $a = v - u$ | $v = 1 + a$ |
    | $j$ | $b = w - v$ | $w = 1 + a + b$ |

    So `a` and `b` are allowed if and only if `1 + a` and `1 + a + b` are not negative. Two
    conditions replace 28. We compare both answers for 49 rows.
    """)


@app.cell
def _(show, too_early):
    def multipliers(a, b):
        return 1, 1 + a, 1 + a + b

    rows = [(a, b) for a in range(-3, 4) for b in range(-3, 4)]
    show(
        all(
            too_early(a, b).is_empty() == (min(multipliers(a, b)) >= 0) for a, b in rows
        )
    )
    return (multipliers,)


@app.cell
def _(ic, show):
    allowed = ic.Set(
        "{ Row[a,b] : a >= -1 and a + b >= -1 and a <= 3 and -3 <= b <= 3 }"
    )
    show(allowed.plot())


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    The axis `i` shows `a`, and the axis `j` shows `b`. Each point is an allowed row, for
    `a` and `b` from -3 to 3. The row `a = 0`, `b = -2` from above is missing.

    The conditions do not depend on the size of the loop. If `i` runs up to `N` and `R`
    starts at time `N`, the same multipliers prove that no read is too early, for every `N`.

    Farkas' lemma holds for all rational points, not only for integers. A row can be right
    for all integer points and still have a negative distance at a fraction. Icosa then
    checks the row on the integer points.

    **Exercise.** Find the multipliers of the row `a = 2`, `b = -3`. Is the row allowed?
    """)


@app.cell(hide_code=True)
def _(multipliers, solution, too_early):
    solution(
        (multipliers(2, -3), too_early(2, -3).is_empty()),
        "Yes. The multipliers are 1, 3 and 0, and none is negative. The distance is "
        "`(6 - i) + 3*(i - j)`.",
    )


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    **Exercise.** The row `a = -2`, `b = 3` is not allowed. Which corner of the triangle
    shows this?
    """)


@app.cell(hide_code=True)
def _(ic, multipliers, solution, too_early):
    solution(
        [multipliers(-2, 3), ic.Set("{ R[6,0] }") <= too_early(-2, 3)],
        "`R[6,0]`. The multiplier `v` is -1. At this corner `6 - i` and `j` are 0, so only "
        "the term with `v` is left. The distance is -6.",
    )


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Rows for a grid

    Farkas' lemma tells us which rows are allowed. There are still many of them, and a
    scheduler has to choose. We compare two algorithms on a grid in which every instance
    needs its left and its lower neighbour.
    """)


@app.cell
def _(ic, show):
    grid = ic.Set("{ G[i,j] : 0 <= i,j < 4 }")
    right = ic.Relation("{ G[i,j] -> G[i+1,j] }").restrict(grid, grid)
    up = ic.Relation("{ G[i,j] -> G[i,j+1] }").restrict(grid, grid)

    def chain(pairs):
        return ic.Problem(
            grid, [ic.Rule.before("flow", pairs), ic.Rule.near("close", pairs)]
        )

    show(grid.plot(arrows={"right": right, "up": up}))
    return chain, grid, right, up


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    A row `a*i + b*j` changes by `a` along the arrows to the right and by `b` along the
    arrows up. So a row is allowed if `a >= 0` and `b >= 0`. A row **carries** a dependence
    if the change is positive.

    | Row | Change to the right | Change upwards | Carries |
    |:--|:--|:--|:--|
    | `i` | 1 | 0 | right |
    | `j` | 0 | 1 | up |
    | `i + j` | 1 | 1 | both |

    ## Pluto

    The algorithm **Pluto** looks for loops that can be tiled. It works as follows:

    1. No remaining dependence may have a negative distance in the new row.
    2. The new row must not be a combination of the rows before it, such as their sum.
    3. Among these rows, take one with a small distance between the pairs that are named with
       `near`. If several are equal, take small coefficients.

    Rows that meet the first condition for the same dependences form a permutable band. If
    no further row exists, Pluto starts a new band. It then looks only at the dependences
    that no row has carried yet.
    """)


@app.cell
def _(chain, right, show, up):
    def times(schedule):
        return schedule.map().simplify()

    pluto = chain(right | up).solve("pluto")
    show(times(pluto))
    return pluto, times


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    The first two entries of the time are `i` and `j`. All three rows in the table have a
    largest distance of 1. The rows `i` and `j` have smaller coefficients than `i + j`, so
    Pluto takes one of them first and the other one second.

    Both loops are serial, but they can be tiled:
    """)


@app.cell
def _(pluto, show):
    def levels(schedule):
        [band] = schedule.bands()
        return band.permutable, band.coincident

    show(levels(pluto))
    return (levels,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Feautrier

    The algorithm of **Feautrier** looks for a row that carries as many dependences as
    possible. The following rows can ignore the dependences that are already carried. It
    stops when no dependence is left.
    """)


@app.cell
def _(chain, levels, right, show, times, up):
    feautrier = chain(right | up).solve("feautrier")
    show((times(feautrier), levels(feautrier)))


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    The first entry is `i + j`, which carries both dependences. A second loop is left, but
    it has no dependences. Icosa therefore lists only one level. All instances with the same
    `i + j` can run at the same time.

    | | Pluto | Feautrier |
    |:--|:--|:--|
    | Rows on the grid | `i`, `j` | `i + j` |
    | Aim | few and short distances, loops for tiling | few serial loops on the outside |
    | Parallelism | in the outer loop, if a row has only zero distances | in the inner loops |

    A parallel outer loop is usually better on a processor with several cores, because the
    cores then have to wait for each other only once.

    **Exercise.** Now every instance needs only its lower neighbour. Which algorithm gives a
    parallel outer loop?
    """)


@app.cell(hide_code=True)
def _(chain, levels, solution, up):
    solution(
        [levels(chain(up).solve(name)) for name in ("pluto", "feautrier")],
        "Pluto. The row `i` has the distance 0 for all pairs, so it comes first, and its loop "
        "is parallel. Feautrier starts with the row `j`, because it carries all dependences.",
    )


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    **Exercise.** Let the distances be `(1,-1)` and `(0,1)`. Which rows does each algorithm
    find? Start with the conditions for `a` and `b`.
    """)


@app.cell(hide_code=True)
def _(chain, grid, ic, solution, times, up):
    leaning = ic.Relation("{ G[i,j] -> G[i+1,j-1] }").restrict(grid, grid)
    solution(
        [times(chain(leaning | up).solve(name)) for name in ("pluto", "feautrier")],
        "The changes are `a - b` and `b`. Both must not be negative. Pluto finds `i` and then "
        "`i + j`. Feautrier needs `b >= 1` and `a - b >= 1` to carry both. The smallest solution "
        "is `2*i + j`.",
    )


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Both algorithms on the product

    We compare both on the polynomial product. `near` asks for a short time between writing
    and reading `Z`.
    """)


@app.cell
def _(ic, levels, show):
    domain = ic.Set("{ S[i] : 0 <= i <= 6; T[i,j] : 0 <= i,j <= 3 }")
    schedule = ic.Relation("{ S[i] -> [0,i,0]; T[i,j] -> [1,i,j] }").restrict(domain)
    updates = ic.Relation("{ S[i] -> Z[i]; T[i,j] -> Z[i+j] }").restrict(domain)
    facts = ic.Accesses(
        must_writes=updates, reads=updates.restrict(ic.Set("{ T[i,j] }"))
    ).analyze(domain, ic.Times(schedule))
    product = facts.problem([ic.Rule.near("reuse", facts.raw)])
    show([levels(product.solve(name)) for name in ("pluto", "feautrier")])
    return (product,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    Pluto finds the diagonals `i + j`. All dependences stay within a diagonal, so the outer
    loop is parallel. Feautrier runs all `S` first and then the products, one value of `i`
    after the other. Its outer loop is serial, and `j` is parallel.

    **Exercise.** Check the last sentence. Print the loops of Feautrier's schedule.
    """)


@app.cell(hide_code=True)
def _(product, solution):
    solution(
        product.solve("feautrier").loops(),
        "Time 0 contains all `S[i]`. Time `i + 1` contains the products with this `i`, which add to "
        "four different elements of `Z`.",
    )


@app.cell(hide_code=True)
def _(navigation):
    navigation(7)


if __name__ == "__main__":
    app.run()
