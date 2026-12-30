import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import icosa as ic
    import marimo as mo

    from lesson import arrows, show, solution

    return arrows, ic, mo, show, solution


@app.cell
def _(mo):
    mo.md(r"""
    # 7. Dependences

    Two statement instances are **dependent** if they access the same array element,
    at least one of them writes it, and one runs before the other.
    A transformation that keeps the order of every dependent pair preserves the result.

    We use the polynomial product from the previous notebooks, with four coefficients per input.

    ```c
    for (i = 0; i <= 6; ++i)
    S:  Z[i] = 0;
    for (i = 0; i <= 3; ++i)
        for (j = 0; j <= 3; ++j)
    T:      Z[i+j] += A[i] * B[j];
    ```

    It is described by a domain, a schedule and the access relations.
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
def _(mo):
    mo.md(r"""
    ## Execution order

    Instances run in the lexicographic order of their schedule times.
    `lex_less_than` returns every pair whose first instance runs before the second.
    """)


@app.cell
def _(schedule, show):
    before = schedule.lex_less_than(schedule)
    show()
    return (before,)


@app.cell
def _(mo):
    mo.md(r"""
    **Exercise.** Check that `S[2]` runs before `T[0,0]`.
    """)


@app.cell
def _(before, ic, solution):
    pair = ic.Relation("{ S[2] -> T[0,0] }")
    solution(pair <= before)


@app.cell
def _(mo):
    mo.md(r"""
    ## Memory-based dependences

    There are three kinds of dependence.

    | Kind | First access | Second access |
    |---|---|---|
    | **Flow** (read after write) | write | read |
    | **Anti** (write after read) | read | write |
    | **Output** (write after write) | write | write |

    For flow dependences, compose the writes with the inverse of the reads.
    This links every write to every read of the same element.
    Then keep the pairs in which the write runs first.

    $$\mathit{flow} = (\mathit{writes} \mathbin{;} \mathit{reads}^{-1}) \cap \mathit{before}$$

    `a.then(b)` applies `a` first and `b` second. `r.T` is the inverse of `r`.
    """)


@app.cell
def _(before, reads, show, writes):
    flow = writes.then(reads.T) & before
    show()
    return (flow,)


@app.cell
def _(mo):
    mo.md(r"""
    To plot the dependences between instances of `T`, restrict both ends to `T`.
    Each arrow points from the write to the read.
    """)


@app.cell
def _(arrows, flow, ic, show):
    T = ic.Set("{ T[i,j] }")
    show(arrows(flow.restrict(T, T)))
    return (T,)


@app.cell
def _(mo):
    mo.md(r"""
    All instances with the same `i + j` update the same element of `Z`,
    so the arrows stay on the diagonals.

    **Exercise.** Compute the anti and output dependences.
    Are there pairs among them that `flow` does not contain?
    """)


@app.cell
def _(before, flow, reads, solution, writes):
    anti = reads.then(writes.T) & before
    output = writes.then(writes.T) & before
    # T reads every element that it writes, so no new pair appears.
    solution((anti | output) <= flow)


@app.cell
def _(mo):
    mo.md(r"""
    ## Value-based dependences

    Memory-based flow includes pairs that exchange no value. `T[0,3]` writes `Z[3]`,
    and `T[2,1]` reads it, but `T[1,2]` overwrites `Z[3]` in between.
    A **value-based** dependence links each read only to the **last** write before it.

    `Accesses.analyze` computes these dependences exactly.
    """)


@app.cell
def _(domain, ic, reads, schedule, show, writes):
    accesses = ic.Accesses(must_writes=writes, reads=reads)
    facts = accesses.analyze(domain, ic.Times(schedule))
    show()
    return (facts,)


@app.cell
def _(T, arrows, facts, show):
    show(arrows(facts.raw.restrict(T, T)))


@app.cell
def _(mo):
    mo.md(r"""
    The result has three relations: `raw` for flow, `war` for anti and `waw` for output dependences.

    **Exercise.** Which instance writes the value of `Z[3]` that `T[2,1]` reads?
    """)


@app.cell
def _(facts, ic, solution):
    read = ic.Set("{ T[2,1] }")
    solution(facts.raw.preimage(read).points())


@app.cell
def _(mo):
    mo.md(r"""
    ### Reads without a write

    No statement writes `A` or `B`, so their values come from outside the program.
    `live_in` contains these reads.
    """)


@app.cell
def _(facts, ic, show):
    first = ic.Set("{ T[0,0] }")
    show(facts.live_in.image(first).points())


@app.cell
def _(mo):
    mo.md(r"""
    ## Conditional writes

    A write under a condition may or may not happen.

    ```c
    P:  x = 0;
    Q:  if (c) x = 1;
    R:  y = x;
    ```

    Pass it as `may_writes`. `R` can then receive its value from either write.
    """)


@app.cell
def _(ic, show):
    order = ic.Relation("{ P[] -> [0]; Q[] -> [1]; R[] -> [2] }")
    conditional = ic.Accesses(
        must_writes=ic.Relation("{ P[] -> x[] }"),
        may_writes=ic.Relation("{ Q[] -> x[] }"),
        reads=ic.Relation("{ R[] -> x[] }"),
    )
    possible = conditional.analyze(order.domain(), ic.Times(order))
    show(possible.raw.pairs())
    return (order,)


@app.cell
def _(mo):
    mo.md(r"""
    **Exercise.** Make the write in `Q` unconditional. Which flow dependence disappears, and why?
    """)


@app.cell
def _(ic, order, solution):
    unconditional = ic.Accesses(
        must_writes=ic.Relation("{ P[] -> x[]; Q[] -> x[] }"),
        reads=ic.Relation("{ R[] -> x[] }"),
    )
    # Q always overwrites x, so R never sees the value from P.
    solution(unconditional.analyze(order.domain(), ic.Times(order)).raw.pairs())


@app.cell
def _(mo):
    mo.md(r"""
    ## Checking a transformation

    A new schedule must keep all three kinds of dependence.
    Subtract its order from their union. Whatever remains is violated.

    Here we interchange the two loops of `T`.
    """)


@app.cell
def _(T, arrows, domain, facts, ic, show):
    dependences = facts.raw | facts.war | facts.waw
    interchanged = ic.Relation("{ S[i] -> [0,i,0]; T[i,j] -> [1,j,i] }").restrict(
        domain
    )
    violated = dependences - interchanged.lex_less_than(interchanged)
    show(arrows(violated.restrict(T, T)))
    return (dependences,)


@app.cell
def _(mo):
    mo.md(r"""
    Every dependence between instances of `T` is violated.
    With integers the final result would still be correct, because the order of a sum does not matter.
    Dependence analysis does not use this property, so its answer is conservative.

    **Exercise.** Find another schedule for `T` that violates no dependence.
    """)


@app.cell
def _(dependences, domain, ic, solution):
    skewed = ic.Relation("{ S[i] -> [0,i,0]; T[i,j] -> [1,i+j,i] }").restrict(domain)
    solution((dependences - skewed.lex_less_than(skewed)).is_empty())


if __name__ == "__main__":
    app.run()
