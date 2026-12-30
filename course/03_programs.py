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
    # 3. Modelling a program

    To analyse a program, we describe three things with sets and relations: which
    statements run, when they run, and which memory they access.

    We use one program in most notebooks from here on. It multiplies two polynomials
    with four coefficients each. `A` and `B` hold the coefficients. `Z[k]` adds up all
    products `A[i] * B[j]` with `i + j = k`.

    ```c
    for (i = 0; i <= 6; ++i)
    S:  Z[i] = 0;
    for (i = 0; i <= 3; ++i)
        for (j = 0; j <= 3; ++j)
    T:      Z[i+j] += A[i] * B[j];
    ```
    """)


@app.cell
def _(show):
    import icosa as ic

    show()
    return (ic,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Instances and domains

    An **instance** is one execution of a statement. We write the name of the statement
    with the values of its loop variables. `T[2,1]` is the execution of `T` with `i = 2`
    and `j = 1`.

    The **iteration domain** is the set of all instances. The loop bounds become its
    conditions.
    """)


@app.cell
def _(ic, show):
    domain = ic.Set("{ S[i] : 0 <= i <= 6; T[i,j] : 0 <= i,j <= 3 }")
    show(domain.plot())
    return (domain,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    Other loops translate in the same way.

    | Code | Condition |
    |:--|:--|
    | `for (i = 2; i < N; ++i)` | `2 <= i < N` |
    | `for (i = 2; i < N; i += 3)` | `2 <= i < N and (i - 2) % 3 = 0` |
    | `for (j = i; j < N; ++j)` | `i <= j < N` |
    | `if (i != j)` | `i != j` |

    Bounds and conditions must be quasi-affine in the outer loop variables and the
    parameters. A condition on data, such as `if (x[i] > 0)`, is not. In that case the
    instance stays in the domain, and its writes are described as conditional.
    *Dependences* shows how.

    **Exercise.** Define the iteration domain of `R` and plot it for `N = 8`.

    ```c
    for (i = 0; i < N; ++i)
        for (j = i; j < N; j += 2)
    R:      x[i] += y[j];
    ```
    """)


@app.cell(hide_code=True)
def _(ic, solution):
    triangular = ic.Set("[N] -> { R[i,j] : 0 <= i <= j < N and (j - i) % 2 = 0 }")
    solution(
        triangular.bind({"N": 8}).plot(),
        "The inner loop starts at `i` and adds 2 each time, so `j - i` is always even.",
    )


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Schedules

    A domain does not say in which order its instances run. These two loop nests have
    the same domain:

    ```c
    for (i = 0; i <= 3; ++i)            for (j = 0; j <= 3; ++j)
        for (j = 0; j <= 3; ++j)            for (i = 0; i <= 3; ++i)
    T:      ...                         T:      ...
    ```

    A **schedule** gives every instance a time. A time is a tuple of integers. The first
    coordinate in which two times differ decides which one is earlier: `[0,6,0]` comes
    before `[1,0,0]`, and `[1,2,3]` before `[1,3,0]`. This is the **lexicographic order**.
    """)


@app.cell
def _(domain, ic, show):
    schedule = ic.Relation("{ S[i] -> [0,i,0]; T[i,j] -> [1,i,j] }").restrict(domain)
    show()
    return (schedule,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    The first coordinate puts all of `S` before all of `T`. The others are the loop
    variables from the outside in. All times need the same number of coordinates, so `S`
    gets a 0 at the end.

    `schedule.lex_less_than(schedule)` relates every instance to all later ones. After
    `T[3,1]`, only two instances remain.
    """)


@app.cell
def _(ic, schedule, show):
    later = schedule.lex_less_than(schedule)
    show(later.image(ic.Set("{ T[3,1] }")).points())


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    To find the schedule of a program, go from the outermost loop inwards:

    1. For a loop, add its variable. If the loop counts downwards, add the variable with a
       minus sign, because smaller times run first.
    2. For several statements or loops one after the other, add their position: 0, 1, 2, ...
    3. Fill short tuples with 0 at the end.

    In a program without parallel loops, every instance has its own time. The positions in
    step 2 make sure of this when statements share a loop. *Dependences* explains what equal
    times mean.

    ## Loops of a schedule

    Icosa can print the loops that run a schedule. `Schedule.from_map` needs a `Problem`,
    which contains the instances and the pairs of instances that must stay in order. The
    list of pairs is empty for now. *Dependences* fills it.
    """)


@app.cell
def _(domain, ic, schedule, show):
    def loops(domain, schedule):
        problem = ic.Problem(domain, [])
        return ic.Schedule.from_map(problem, schedule).loops()

    show(loops(domain, schedule))
    return (loops,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    These are the loops of the program. `x0` and `x1` are the coordinates of the
    instance, and `emit` runs it. The range `[0, 6]` includes 6.

    If we exchange `i` and `j` in the time of `T`, we get the second loop nest from above.
    """)


@app.cell
def _(domain, ic, loops, show):
    interchanged = ic.Relation("{ S[i] -> [0,i,0]; T[i,j] -> [1,j,i] }").restrict(
        domain
    )
    show(loops(domain, interchanged))


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    Both schedules run the same instances. *Dependences* shows how to
    decide whether both compute the same result.

    **Exercise.** Write the schedule of this program and check it by printing its loops.

    ```c
    for (i = 0; i < 4; ++i) {
    U:  x[i] = 0;
        for (j = 0; j < 4; ++j)
    V:      x[i] += y[i][j];
    }
    ```
    """)


@app.cell(hide_code=True)
def _(ic, loops, solution):
    row_domain = ic.Set("{ U[i] : 0 <= i < 4; V[i,j] : 0 <= i,j < 4 }")
    row_schedule = ic.Relation("{ U[i] -> [i,0,0]; V[i,j] -> [i,1,j] }").restrict(
        row_domain
    )
    solution(
        loops(row_domain, row_schedule),
        "The loop over `i` contains both statements, so `i` comes first. Inside it, `U` has "
        "position 0 and the loop over `j` has position 1. The time of `U` is filled with 0.",
    )
    return (row_domain,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    **Exercise.** We keep the domain of `U` and `V`. Which loops does the schedule
    `U[i] -> [0,-i,0]; V[i,j] -> [1,i,j]` describe? Predict them, then print them.
    """)


@app.cell(hide_code=True)
def _(ic, loops, row_domain, solution):
    backwards = ic.Relation("{ U[i] -> [0,-i,0]; V[i,j] -> [1,i,j] }").restrict(
        row_domain
    )
    solution(
        loops(row_domain, backwards),
        "The position now comes first, so all of `U` runs before all of `V`. `U` runs "
        "backwards. Icosa counts the time `t1` upwards and computes `x0` from it.",
    )


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Accesses

    An **access relation** maps an instance to the memory **locations** that it reads or
    writes. A location is also written as a point: `Z[3]` is an
    element of an array, and `x[]` is a single variable. The index of an array must be
    quasi-affine. `x[y[i]]` is not allowed, because its index depends on data.
    """)


@app.cell
def _(domain, ic, show):
    writes = ic.Relation("{ S[i] -> Z[i]; T[i,j] -> Z[i+j] }").restrict(domain)
    reads = ic.Relation(
        "{ T[i,j] -> Z[i+j]; T[i,j] -> A[i]; T[i,j] -> B[j] }"
    ).restrict(domain)
    show()
    return reads, writes


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    `Z[i+j] += ...` reads and writes `Z[i+j]`, so it appears in both relations.

    `image` and `preimage` answer simple questions. What does `T[2,1]` read?
    """)


@app.cell
def _(ic, reads, show):
    show(reads.image(ic.Set("{ T[2,1] }")).points())


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    Which instances write `Z[3]`?
    """)


@app.cell
def _(ic, show, writes):
    show(writes.preimage(ic.Set("{ Z[3] }")).points())


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    Each location must have only one description. If two pointers lead to the same array,
    use one tuple name for both and count the coordinates from the same first element.

    **Exercise.** Here `q` points to the fifth element of the array `p`. Model the reads
    and writes. Which locations are both read and written?

    ```c
    q = p + 4;
    for (i = 0; i < 8; ++i)
    C:  q[i] = p[i];
    ```
    """)


@app.cell(hide_code=True)
def _(ic, solution):
    copies = ic.Set("{ C[i] : 0 <= i < 8 }")
    copy_reads = ic.Relation("{ C[i] -> p[i] }").restrict(copies)
    copy_writes = ic.Relation("{ C[i] -> p[i+4] }").restrict(copies)
    solution(
        (copy_reads.range() & copy_writes.range()).points(),
        "`q[i]` is the same location as `p[i+4]`. The last four instances copy values that "
        "the first four have written. With separate names for `p` and `q` we would miss this.",
    )


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Checking array bounds

    A program is out of bounds if it accesses a location that does not exist. Subtract the
    allocated locations from the accessed ones. The result must be empty.
    """)


@app.cell
def _(ic, reads, show, writes):
    accessed = (reads | writes).range()
    allocated = ic.Set("{ Z[i] : 0 <= i < 7; A[i] : 0 <= i < 4; B[i] : 0 <= i < 4 }")
    show((accessed - allocated).is_empty())
    return accessed, allocated


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    If `Z` has only 6 elements, the difference contains the missing location, and
    `preimage` finds the instances that write it.
    """)


@app.cell
def _(accessed, allocated, ic, show, writes):
    missing = accessed - (allocated - ic.Set("{ Z[6] }"))
    show((missing.points(), writes.preimage(missing).points()))


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    **Exercise.** `X` and `Y` have `N` elements. Which instances of this filter read
    outside of `X`? Find the answer for every `N >= 2`.

    ```c
    for (i = 0; i < N; ++i)
    F:  Y[i] = X[i-1] + X[i] + X[i+1];
    ```
    """)


@app.cell(hide_code=True)
def _(ic, solution):
    filters = ic.Set("[N] -> { F[i] : 0 <= i < N and N >= 2 }")
    filter_reads = ic.Relation(
        "{ F[i] -> X[i-1]; F[i] -> X[i]; F[i] -> X[i+1] }"
    ).restrict(filters)
    outside = filter_reads.range() - ic.Set("[N] -> { X[i] : 0 <= i < N }")
    solution(
        filter_reads.preimage(outside).simplify(),
        "The first and the last one. `F[0]` reads `X[-1]` and `F[N-1]` reads `X[N]`. "
        "The loop must run from 1 to `N - 2`.",
    )


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## The complete model

    | Part | Question | Object |
    |:--|:--|:--|
    | Domain | Which instances run? | Set of instances |
    | Schedule | When do they run? | Relation from instances to times |
    | Accesses | Which memory do they use? | Relations from instances to locations |

    The model does not say what a statement computes, only which memory it uses. This is
    enough to decide whether a new order is safe. *Dependences* uses all three parts to
    decide this, and *Loop transformations* changes the schedule.
    """)


@app.cell(hide_code=True)
def _(navigation):
    navigation(3)


if __name__ == "__main__":
    app.run()
