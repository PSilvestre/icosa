import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import marimo as mo

    from lesson import arrows, show, solution

    return arrows, mo, show, solution


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    # 4. Dependences

    Changing the order of a program can change its result. Dependences tell us which
    pairs of instances must keep their order.

    Two statement instances are **dependent** if they access the same memory location,
    at least one of them writes it, and one runs before the other. If a new order
    keeps every dependent pair in order, the result stays the same.
    """)


@app.cell
def _(show):
    import icosa as ic

    show()
    return (ic,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Three kinds of dependence

    This program runs three statements once each.

    ```c
    P:  x = 1;
    R:  y = x;
    Q:  x = 2;
    ```

    | Kind | First access | Second access | Here |
    |:--|:--|:--|:--|
    | **Flow** (read after write) | write | read | `P` before `R` |
    | **Anti** (write after read) | read | write | `R` before `Q` |
    | **Output** (write after write) | write | write | `P` before `Q` |

    Flow carries a value from the write to the read. Anti and output dependences exist
    only because `x` is used twice. If `Q` wrote to a new variable, both would disappear.

    As in notebook 3, we describe the program by its execution times and its accesses.
    Empty brackets mean that a statement has no loop around it.
    """)


@app.cell
def _(ic, show):
    times = ic.Relation("{ P[] -> [0]; R[] -> [1]; Q[] -> [2] }")
    x_writes = ic.Relation("{ P[] -> x[]; Q[] -> x[] }")
    x_reads = ic.Relation("{ R[] -> x[] }")
    show()
    return times, x_reads, x_writes


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    Three steps give the flow dependences.

    1. `x_writes.then(x_reads.T)` links every write to every read of the same location.
       `T` reverses a relation, and `a.then(b)` applies `a` first and `b` second.
    2. `times.lex_less_than(times)` contains every pair whose first instance runs earlier.
    3. The intersection keeps the pairs in which the write runs before the read.
    """)


@app.cell
def _(show, times, x_reads, x_writes):
    earlier = times.lex_less_than(times)
    show((x_writes.then(x_reads.T) & earlier).pairs())
    return (earlier,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    **Exercise.** Compute the anti and the output dependences in the same way.
    """)


@app.cell(hide_code=True)
def _(earlier, solution, x_reads, x_writes):
    x_anti = x_reads.then(x_writes.T) & earlier
    x_output = x_writes.then(x_writes.T) & earlier
    solution(
        (x_anti.pairs(), x_output.pairs()),
        "Only the two access relations change: read then write, and write then write.",
    )


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Dependences between iterations

    We return to the polynomial product, with four coefficients per input.

    ```c
    for (i = 0; i <= 6; ++i)
    S:  Z[i] = 0;
    for (i = 0; i <= 3; ++i)
        for (j = 0; j <= 3; ++j)
    T:      Z[i+j] += A[i] * B[j];
    ```

    `T` reads `Z[i+j]` and then writes it. Icosa assumes this order in every instance:
    all its reads happen before its writes.
    """)


@app.cell
def _(ic, show):
    domain = ic.Set("{ S[i] : 0 <= i <= 6; T[i,j] : 0 <= i,j <= 3 }")
    schedule = ic.Relation("{ S[i] -> [0,i,0]; T[i,j] -> [1,i,j] }").restrict(domain)
    writes = ic.Relation("{ S[i] -> Z[i]; T[i,j] -> Z[i+j] }").restrict(domain)
    reads = ic.Relation(
        "{ T[i,j] -> Z[i+j]; T[i,j] -> A[i]; T[i,j] -> B[j] }"
    ).restrict(domain)
    show()
    return domain, reads, schedule, writes


@app.cell
def _(reads, schedule, show, writes):
    before = schedule.lex_less_than(schedule)
    flow = writes.then(reads.T) & before
    show(flow.simplify())
    return (flow,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    Read the result one line at a time. `S[i]` writes the element that `T[u,v]` reads
    when `i = u + v`. `T[i,j]` writes the element that a later `T[u,v]` reads when
    `i + j = u + v`.

    The plot shows the second line. Each arrow points from a write to a read. All
    instances on a diagonal have the same `i + j`, so they use the same element of `Z`.
    """)


@app.cell
def _(arrows, domain, flow, ic, show):
    products = domain & ic.Set("{ T[i,j] }")
    show(arrows(products, flow=flow))
    return (products,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    `T[2,1]` reads `Z[3]`. These instances write `Z[3]` before that:
    """)


@app.cell
def _(flow, ic, show):
    reader = ic.Set("{ T[2,1] }")
    show(flow.preimage(reader).points())
    return (reader,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    These dependences are **memory-based**: they link all accesses to the same location,
    even if other writes happen in between.

    ## Value-based dependences

    `T[2,1]` sees only the value of the last write, `T[1,2]`. A **value-based**
    dependence leaves out the pairs that a write in between has cut off.

    | Kind | From | To |
    |:--|:--|:--|
    | Flow (`raw`) | the last write before a read | that read |
    | Anti (`war`) | a read | the next write |
    | Output (`waw`) | a write | the next write |

    `Accesses` collects what the program does with memory. `must_writes` are writes
    that always happen. `entry` lists the locations that have a value before the
    program starts, and `exit` the ones that are used after it ends. `analyze` needs the
    instances and their execution order.
    """)


@app.cell
def _(domain, ic, reader, reads, schedule, show, writes):
    accesses = ic.Accesses(
        must_writes=writes,
        reads=reads,
        entry=ic.Set("{ A[i] : 0 <= i <= 3; B[i] : 0 <= i <= 3 }"),
        exit=ic.Set("{ Z[i] : 0 <= i <= 6 }"),
    )
    facts = accesses.analyze(domain, ic.Times(schedule))
    show(facts.raw.preimage(reader).points())
    return (facts,)


@app.cell
def _(arrows, facts, products, show):
    show(arrows(products, flow=facts.raw))


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    Only the short arrows remain. The long ones follow from chains of short ones:
    `T[0,3]` before `T[1,2]` and `T[1,2]` before `T[2,1]` give `T[0,3]` before `T[2,1]`.
    An order that keeps the short arrows therefore keeps all of them.

    `facts.war` is empty for this program. `T` overwrites the element that it has just
    read, so the output dependence that starts at `T` already protects this read.

    **Exercise.** `T[0,3]` also reads `Z[3]`. Where does its value come from?
    Predict the answer, then check it.
    """)


@app.cell(hide_code=True)
def _(facts, ic, solution):
    first = ic.Set("{ T[0,3] }")
    solution(
        facts.raw.preimage(first).points(),
        "`T[0,3]` is the first product on its diagonal, so it reads the zero written by `S[3]`.",
    )


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Checking a new order

    Which orders keep the result? We can run the program in any order and look.
    This function executes the instances by increasing time.
    """)


@app.cell
def _(schedule, show):
    def run(schedule):
        A, B, Z = [1, 2, 3, 4], [5, 6, 7, 8], [0] * 7
        for (name, point), _ in sorted(schedule.pairs(), key=lambda pair: pair[1][1]):
            if name == "S":
                Z[point[0]] = 0
            else:
                i, j = point
                Z[i + j] += A[i] * B[j]
        return Z

    show(run(schedule))
    return (run,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    Now we run all products first and the zeros last.
    """)


@app.cell
def _(domain, ic, run, show):
    zeros_last = ic.Relation("{ S[i] -> [1,i,0]; T[i,j] -> [0,i,j] }").restrict(domain)
    show(run(zeros_last))
    return (zeros_last,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    The result is lost. The dependences tell us this without running anything.
    Remove every dependent pair that the new order keeps. The remaining pairs are **violated**.
    """)


@app.cell
def _(facts, show, zeros_last):
    dependences = facts.raw | facts.war | facts.waw

    def violated(schedule):
        return dependences - schedule.lex_less_than(schedule)

    show(violated(zeros_last).pairs())
    return (violated,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    An order without violations is always correct. An order with violations can still be
    correct by luck or for a reason that the analysis does not know. Swapping the two
    loops of `T` is an example.
    """)


@app.cell
def _(arrows, domain, ic, products, show, violated):
    swapped = ic.Relation("{ S[i] -> [0,i,0]; T[i,j] -> [1,j,i] }").restrict(domain)
    show(arrows(products, violated=violated(swapped)))
    return (swapped,)


@app.cell
def _(run, schedule, show, swapped):
    show(run(swapped) == run(schedule))


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    The swap reverses every arrow, but the sums stay the same because integer addition
    can be done in any order. Dependence analysis does not use this fact, so it rejects the swap.

    **Exercise.** Which of the two loops of `T` can run backwards without violating a
    dependence? Predict the answer from the arrows, then check both.
    """)


@app.cell(hide_code=True)
def _(domain, ic, solution, violated):
    j_backwards = ic.Relation("{ S[i] -> [0,i,0]; T[i,j] -> [1,i,-j] }").restrict(
        domain
    )
    i_backwards = ic.Relation("{ S[i] -> [0,i,0]; T[i,j] -> [1,-i,j] }").restrict(
        domain
    )
    solution(
        (violated(j_backwards).is_empty(), violated(i_backwards).is_empty()),
        "The `j` loop. Along every arrow `i` grows by one, so an outer loop over "
        "increasing `i` already orders both ends. Reversing `i` turns every arrow around.",
    )


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    **Exercise.** Can this loop be split into one loop for `W` and a second loop for `U`?
    Compute the dependences and find the violated ones.

    ```c
    for (i = 0; i < 4; ++i) {
    W:  t = x[i];
    U:  y[i] = t;
    }
    ```
    """)


@app.cell(hide_code=True)
def _(ic, solution):
    copy = ic.Set("{ W[i] : 0 <= i < 4; U[i] : 0 <= i < 4 }")
    together = ic.Relation("{ W[i] -> [i,0]; U[i] -> [i,1] }").restrict(copy)
    split = ic.Relation("{ W[i] -> [0,i]; U[i] -> [1,i] }").restrict(copy)
    copy_facts = ic.Accesses(
        must_writes=ic.Relation("{ W[i] -> t[]; U[i] -> y[i] }").restrict(copy),
        reads=ic.Relation("{ W[i] -> x[i]; U[i] -> t[] }").restrict(copy),
        entry=ic.Set("{ x[i] : 0 <= i < 4 }"),
        exit=ic.Set("{ y[i] : 0 <= i < 4 }"),
    ).analyze(copy, ic.Times(together))
    kept = split.lex_less_than(split)
    solution(
        ((copy_facts.raw - kept).pairs(), (copy_facts.war - kept).pairs()),
        "No. All flow dependences are kept, but the anti dependences are violated. "
        "`W[1]` overwrites `t` before `U[0]` has read it, so every `y[i]` would get `x[3]`. "
        "Checking flow alone is not enough. Giving each iteration its own `t[i]` removes "
        "the anti dependences and makes the split valid.",
    )


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Less certain accesses

    Real programs also contain accesses that are less clear. `Accesses` has an
    argument for each case.

    | Case | Argument | Effect |
    |:--|:--|:--|
    | A write under a condition | `may_writes` | It does not hide earlier writes. |
    | A buffer is released | `kills` | A later read of the old value is reported in `facts.killed`. |
    | A read gets its value from outside | `entry` | The read is listed in `facts.live_in`. |
    | A value is used after the program | `exit` | The last write is listed in `facts.live_out`. |

    The first case changes the flow dependences. The analysis does not know whether `c` is true.

    ```c
    P:  x = 0;
    Q:  if (c) x = 1;
    R:  y = x;
    ```
    """)


@app.cell
def _(ic, show):
    branch_times = ic.Relation("{ P[] -> [0]; Q[] -> [1]; R[] -> [2] }")
    branch = ic.Accesses(
        must_writes=ic.Relation("{ P[] -> x[] }"),
        may_writes=ic.Relation("{ Q[] -> x[] }"),
        reads=ic.Relation("{ R[] -> x[] }"),
    )
    possible = branch.analyze(branch_times.domain(), ic.Times(branch_times))
    show(possible.raw.pairs())
    return (branch_times,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    `R` can read the value of `P` or the value of `Q`, so both must run before it.

    **Exercise.** Remove the condition, so that `Q` always writes. Which flow dependence disappears?
    """)


@app.cell(hide_code=True)
def _(branch_times, ic, solution):
    always = ic.Accesses(
        must_writes=ic.Relation("{ P[] -> x[]; Q[] -> x[] }"),
        reads=ic.Relation("{ R[] -> x[] }"),
    )
    solution(
        always.analyze(branch_times.domain(), ic.Times(branch_times)).raw.pairs(),
        "The one from `P`. `Q` now always overwrites `x`, so `R` never sees the value of `P`.",
    )


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## From dependences to a problem

    `facts.problem()` turns the dependences into a `Problem`: the instances and the pairs
    that must stay in order. `check` accepts a valid order and reports the first
    violated pair of an invalid one.
    """)


@app.cell
def _(facts, ic, schedule, show, zeros_last):
    problem = facts.problem()
    problem.check(schedule)
    try:
        problem.check(zeros_last)
    except ic.Violation as error:
        message = str(error)
    show(message)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    Notebook 5 changes the order step by step. Notebook 6 lets Icosa search for a good one.
    """)


if __name__ == "__main__":
    app.run()
