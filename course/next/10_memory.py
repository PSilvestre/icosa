import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import marimo as mo
    from lesson import show, solution

    return mo, show, solution


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    # 10. Memory

    A value occupies memory from its computation until its last use. The schedule decides how
    many values exist at the same time. This notebook shows how to share memory between values
    and how to check that this is safe.
    """)


@app.cell
def _(show):
    import icosa as ic

    show()
    return (ic,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Shared memory restricts the order

    This loop computes a value in `W` and uses it in `U`.

    ```c
    for (i = 0; i < 4; ++i) {
    W:  t = f(x[i]);
    U:  y[i] = g(t);
    }
    ```

    All iterations use the same variable `t`. We want to split the loop, so that all `W` run
    before all `U`. We count the dependences that this violates, for three ways to store `t`:
    in one variable, in an array with one element per iteration, and in an array with two
    elements.
    """)


@app.cell
def _(ic, show):
    domain = ic.Set("{ W[i] : 0 <= i < 4; U[i] : 0 <= i < 4 }")
    original = ic.Relation("{ W[i] -> [i,0]; U[i] -> [i,1] }").restrict(domain)
    split = ic.Relation("{ W[i] -> [0,i]; U[i] -> [1,i] }").restrict(domain)

    def violated(cell):
        facts = ic.Accesses(
            must_writes=ic.Relation(f"{{ W[i] -> {cell} }}").restrict(domain),
            reads=ic.Relation(f"{{ U[i] -> {cell} }}").restrict(domain),
        ).analyze(domain, ic.Times(original))
        dependences = facts.raw | facts.war | facts.waw
        return dependences - split.lex_less_than(split)

    show({cell: len(violated(cell).pairs()) for cell in ("t[]", "t[i]", "t[i % 2]")})
    return domain, original, split, violated


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    With one element per iteration, the split is legal. With fewer elements, `W` overwrites
    values that `U` still needs. These are anti dependences:
    """)


@app.cell
def _(show, violated):
    show(violated("t[i % 2]").pairs())


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    `U[0]` must read `t[0]` before `W[2]` overwrites it.

    - **Expansion** gives every value its own location. It removes the anti and output
      dependences between iterations, so more orders are legal.
    - **Contraction** lets several values share a location. It saves memory, but it adds anti
      and output dependences.

    ## Live values

    A value is **live** from the instance that computes it to the last instance that reads it.
    The largest number of values that are live at the same time determines how much memory a
    schedule needs.

    `memory` computes this for a schedule of a fixed size. For each statement we give the size
    of its value in bytes and the rules that contain its readers.
    """)


@app.cell
def _(domain, ic, original, show, split):
    flow = ic.Problem(
        domain,
        [ic.Rule.before("flow", ic.Relation("{ W[i] -> U[i] }").restrict(domain))],
    )

    def peak(problem, schedule, sizes):
        plan = ic.Schedule.from_map(problem, schedule).instantiate()
        return plan.memory(sizes).peak_bytes

    show([peak(flow, order, {"W": (8, ["flow"])}) for order in (original, split)])
    return flow, peak


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    The original order needs one value of 8 bytes at a time. After the split, all four values
    are live between the two loops.

    **Exercise.** How many bytes does the split need if the second loop runs backwards? Think
    about the moment when most values are live.
    """)


@app.cell(hide_code=True)
def _(domain, flow, ic, peak, solution):
    backwards = ic.Relation("{ W[i] -> [0,i]; U[i] -> [1,-i] }").restrict(domain)
    solution(
        peak(flow, backwards, {"W": (8, ["flow"])}),
        "Still 32. All four values are live after the first loop, whatever the order of the "
        "second loop is.",
    )


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Memory of the polynomial product

    We extend the product by a third statement that sends each finished element. Afterwards
    the element is not needed any more.

    ```c
    U:  send(Z[k]);      // 0 <= k <= 6
    ```

    We compare two schedules. The first one sends everything at the end. The second one runs
    the diagonals `i + j` and sends each element as soon as it is finished.
    """)


@app.cell
def _(ic, peak, show):
    product = ic.Set(
        "{ S[i] : 0 <= i <= 6; T[i,j] : 0 <= i,j <= 3; U[k] : 0 <= k <= 6 }"
    )
    at_the_end = ic.Relation(
        "{ S[i] -> [0,i,0]; T[i,j] -> [1,i,j]; U[k] -> [2,k,0] }"
    ).restrict(product)
    by_diagonal = ic.Relation(
        "{ S[i] -> [i,0,0]; T[i,j] -> [i+j,1,i]; U[k] -> [k,2,0] }"
    ).restrict(product)
    facts = ic.Accesses(
        must_writes=ic.Relation("{ S[i] -> Z[i]; T[i,j] -> Z[i+j] }").restrict(product),
        reads=ic.Relation("{ T[i,j] -> Z[i+j]; U[k] -> Z[k] }").restrict(product),
    ).analyze(product, ic.Times(at_the_end))
    sums = ic.Problem(product, [ic.Rule.before("flow", facts.raw)])
    sizes = {"S": (8, ["flow"]), "T": (8, ["flow"])}
    show([peak(sums, order, sizes) for order in (at_the_end, by_diagonal)])
    return product, sizes, sums


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    Icosa counts each update as a new value. While `T` runs, its old and its new value are
    both live. So the first schedule needs the 7 elements and one new value, which are
    8 values of 8 bytes. The second schedule needs only 2 values.

    `memory_plan` searches for an order with low memory use.
    """)


@app.cell
def _(show, sizes, sums):
    show(sums.memory_plan(sizes).peak_bytes)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    It finds an order that is as good as the diagonals. The search does not try all orders. If
    its result is too large, a better order may still exist.

    **Exercise.** In another schedule, all `S` run at the beginning. After that, `T` and `U` run
    by diagonals as before. How many bytes does it need?
    """)


@app.cell(hide_code=True)
def _(ic, peak, product, sizes, solution, sums):
    zeros_first = ic.Relation(
        "{ S[i] -> [0,i,0]; T[i,j] -> [1+i+j,0,i]; U[k] -> [1+k,1,0] }"
    ).restrict(product)
    solution(
        peak(sums, zeros_first, sizes),
        "64, as many as the first schedule. The seven zeros are values too, and all of them are "
        "live before the first diagonal starts.",
    )


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Storage with a modulus

    A **ring buffer** uses the location `i % k` for value `i`. It is safe if every value has
    been read for the last time before its location is overwritten.

    The loop below computes `W[i]` and then `R[i]`, which reads the values `i` and `i - 1`.
    """)


@app.cell
def _(ic, show):
    values = ic.Set("{ W[i] : 0 <= i < 8 }")
    order = ic.Relation("{ W[i] -> [i,0]; R[i] -> [i,1] : 0 <= i < 8 }")
    two_points = ic.Relation("{ R[i] -> W[j] : i - 1 <= j <= i and 0 <= i,j < 8 }")

    def ring(size, uses):
        cells = ic.Relation(f"{{ W[i] -> M[i % {size}] }}").restrict(values)
        return ic.Times(order).check_reuse(ic.Reuse(values, cells, uses))

    show([ring(size, two_points).status for size in (1, 2, 3)])
    return order, ring, two_points, values


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    `check_reuse` takes the order, the location of each value and the reads. One location is
    not enough. The witness shows why: `R[1]` still needs the value of `W[0]`, but `W[1]`
    overwrites it first.
    """)


@app.cell
def _(ring, show, two_points):
    show(ring(1, two_points).witness)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    **Exercise.** `R[i]` now reads the values `i`, `i - 1` and `i - 2`. What is the smallest
    safe size?
    """)


@app.cell(hide_code=True)
def _(ic, ring, solution):
    three_points = ic.Relation("{ R[i] -> W[j] : i - 2 <= j <= i and 0 <= i,j < 8 }")
    solution(
        [ring(size, three_points).status for size in (1, 2, 3)],
        "3. With 2 locations, `W[2]` overwrites the value of `W[0]`, which `R[2]` still needs.",
    )
    return (three_points,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Writing in place

    An instance can store its result in the location of a value that it reads, if no other
    instance needs this value later. In `x = f(x)` one location is enough.

    Icosa rejects this by default, because it assumes that an instance needs both locations at
    the same time. `in_place` names the reads that are finished before the write starts.
    """)


@app.cell
def _(ic, show, values):
    updates = ic.Relation("{ W[i] -> W[i-1] : 1 <= i < 8 }")
    one_cell = ic.Relation("{ W[i] -> M[] : 0 <= i < 8 }")
    steps = ic.Times(ic.Relation("{ W[i] -> [i] : 0 <= i < 8 }"))
    show(
        (
            steps.check_reuse(ic.Reuse(values, one_cell, updates)).status,
            steps.check_reuse(
                ic.Reuse(values, one_cell, updates, in_place=updates)
            ).status,
        )
    )


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    Icosa cannot see whether the code of a statement really finishes its read first. You are
    responsible for this information.

    **Exercise.** Which instance reads the value of `W[i]` last, if `R` reads three points?
    Use `lex_max`. After this instance the location is free.
    """)


@app.cell(hide_code=True)
def _(order, solution, three_points):
    reading_order = order.restrict(three_points.domain())
    last_time = three_points.T.then(reading_order).lex_max()
    solution(
        last_time.then(reading_order.T).simplify(),
        "`R[i+2]`, or `R[7]` for the last values. `W[i+3]` runs later, so it can use the "
        "location of `W[i]`. This is the modulus 3.",
    )


if __name__ == "__main__":
    app.run()
