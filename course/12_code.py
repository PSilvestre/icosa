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
    # 12. Code generation

    A schedule says when each instance runs. Code generation turns it into loops that visit
    the instances in this order. This notebook shows where the loop bounds come from, which
    outputs Icosa has, and how to run a transformed program from start to end.
    """)


@app.cell
def _(show):
    import icosa as ic

    show()
    return (ic,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Loop bounds

    The bounds of the outer loop are the bounds of the first time coordinate. A projection
    removes the other coordinates. The bounds of the next loop may use the variables of the
    loops around it.

    We exchange the loops of a triangle. The time of `A[i,j]` is `[j,i]`.
    """)


@app.cell
def _(ic, show):
    triangle = ic.Set("[N] -> { A[i,j] : 0 <= i <= j < N }")
    times = ic.Relation("{ A[i,j] -> [j,i] }").restrict(triangle).range()
    show((times.project(1), times))
    return (triangle,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    The first set gives the outer loop: from 0 to `N - 1`. In the second set, the second
    coordinate lies between 0 and the first one. This is the inner loop.
    """)


@app.cell
def _(ic, show, triangle):
    def scheduled(domain, times):
        schedule = ic.Relation(f"{{ {times} }}").restrict(domain)
        return ic.Schedule.from_map(ic.Problem(domain, []), schedule)

    show(scheduled(triangle, "A[i,j] -> [j,i]").loops())
    return (scheduled,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    Every iteration of the inner loop runs an instance. No test inside the loop is needed.
    `$N` marks a parameter, and both bounds are included.

    **Exercise.** The time of `A[i,j]` is `[i+j, i]`. Derive the bounds of both loops. Start
    with the conditions `0 <= i`, `i <= j` and `j < N`, and replace `j` by `t - i`.
    """)


@app.cell(hide_code=True)
def _(scheduled, solution, triangle):
    solution(
        scheduled(triangle, "A[i,j] -> [i+j,i]").loops(),
        "`i <= t - i` gives `i <= t/2`, rounded down. `t - i < N` gives `i >= t - N + 1`. "
        "The largest `t` is `2N - 2`, at `A[N-1,N-1]`.",
    )


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Steps

    If only every third value is used, the loop needs a step.
    """)


@app.cell
def _(ic, scheduled, show):
    thirds = ic.Set("{ A[i] : 0 <= i < 20 and i % 3 = 1 }")
    show(scheduled(thirds, "A[i] -> [i]").loops())


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    The condition after `where` belongs to the loop. The first value is 1, and the step is
    3. In C this is `for (i = 1; i <= 19; i += 3)`.

    A set can also combine several steps. Each instance still runs only once.
    """)


@app.cell
def _(ic, scheduled, show):
    mixed = ic.Set("{ A[i] : 0 <= i <= 10 and (i % 2 = 0 or i % 3 = 0) }")
    show(scheduled(mixed, "A[i] -> [i]").loops())


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    The loop visits the union of both ranges. The numbers 0 and 6 belong to both, but `A[0]`
    and `A[6]` run once.

    ## Several statements in one loop

    `B` starts two iterations later than `A`. There are two ways to generate this.
    """)


@app.cell
def _(ic, scheduled, show):
    both = ic.Set("[N] -> { A[i] : 0 <= i < N; B[i] : 2 <= i < N }")
    together = scheduled(both, "A[i] -> [i,0]; B[i] -> [i,1]")
    show(together.loops())
    return (together,)


@app.cell
def _(ic, show, together):
    one_loop = ic.Shape().form(ic.Loops.all(), ic.Form.whole())
    show(together.loops(shape=one_loop))


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    The default splits the loop where the range of a statement starts or ends. The loops
    here need no tests, so they are fast. The second cell asks for one loop. It has a
    **guard**: the code is shorter, but it tests the condition in every iteration.

    `context` gives the values of parameters. The generated code then works only for these
    values, and unnecessary conditions disappear.

    **Exercise.** `B` runs only if `N` is at least 5. Generate the loops without and with
    `context={"N": 8}`. What changes?
    """)


@app.cell(hide_code=True)
def _(ic, scheduled, solution):
    optional = ic.Set("[N] -> { A[i] : 0 <= i < 4; B[i] : 0 <= i < 4 and N >= 5 }")
    optional_schedule = scheduled(optional, "A[i] -> [0,i]; B[i] -> [1,i]")
    solution(
        optional_schedule.loops() + "\n\n" + optional_schedule.loops(context={"N": 8}),
        "The test `N >= 5` is gone, because it is true for `N = 8`.",
    )


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Full tiles

    A compiler can turn a loop with a constant number of iterations into vector
    instructions. In a tiled loop, only the last tile can be shorter, but the bound of the
    inner loop is a minimum for every tile.
    """)


@app.cell
def _(ic, scheduled, show):
    blocks = scheduled(
        ic.Set("[N] -> { A[i] : 0 <= i < N }"), "A[i] -> [floor(i / 8), i]"
    )
    show(blocks.loops())
    return (blocks,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    `whole(1)` returns the **full tiles**: the values of the first loop for which all eight
    instances exist.
    """)


@app.cell
def _(blocks, show):
    full = blocks.whole(1)
    show(full)
    return (full,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    A **shape** collects requests about the loops. `cut` gives a region its own loops, and
    `need` proves a property of the result. It fails with an example if the property does
    not hold.
    """)


@app.cell
def _(blocks, full, ic, show):
    in_full_tiles = ic.Loops.at(1).within(full)
    separate_tiles = ic.Shape().cut(full).need(in_full_tiles, "fixed")
    show(blocks.loops(shape=separate_tiles))
    return in_full_tiles, separate_tiles


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    The first loop now runs over the full tiles, and its inner loop always has eight
    iterations. The last tile has a loop of its own.

    `form` chooses what happens to a loop. `unroll(4)` repeats the body four times, so that
    the loop needs a quarter of its iterations. This is **unrolling**.
    """)


@app.cell
def _(blocks, ic, in_full_tiles, separate_tiles, show):
    unrolled = separate_tiles.form(in_full_tiles, ic.Form.unroll(4))
    show(blocks.loops(shape=unrolled))


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    A shape changes the loops but never the order of the instances. The
    [documentation](https://github.com/greenlionlabs/icosa/blob/main/docs/loops.md) lists
    all forms.

    **Exercise.** Remove the inner loop of the full tiles completely with
    `ic.Form.flat()`. What changes without `within(full)`?
    """)


@app.cell(hide_code=True)
def _(blocks, ic, in_full_tiles, separate_tiles, solution):
    flat = separate_tiles.form(in_full_tiles, ic.Form.flat())
    solution(
        blocks.loops(shape=flat),
        "Without `within(full)`, the last tile becomes copies too. It has at most seven "
        "instances. Their number depends on `N`, so most copies are behind a test.",
    )


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Generated code

    `rust()` returns the loops as a Rust function. It calls `emit` for every instance. The
    statements themselves are your part: `emit` receives the name and the coordinates.
    """)


@app.cell
def _(ic, scheduled, show):
    show(scheduled(ic.Set("{ A[i,j] : 0 <= i <= j < 4 }"), "A[i,j] -> [i,j]").rust())


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    Icosa also generates C and CUDA code. These generators are Rust libraries and are not
    available from Python. The [documentation](https://github.com/greenlionlabs/icosa)
    describes them.

    `loop_tree()` returns the loops as objects, so you can write your own generator. These
    are the kinds of nodes that they have without requests:

    | Kind | Content |
    |:--|:--|
    | `scan` | A loop: its variable `index`, its `ranges` and a `body` |
    | `let` | A variable `index` with the `value` that it gets, and a `body` |
    | `if` | `guards` and a `body` |
    | `call` | The `name` of a statement. Its coordinates are the variables `x0`, `x1`, ... |

    Each range of a `scan` has five parts: its lower bounds, its upper bounds, the offset of
    its step, the step, and its guards. With step 1, the loop runs from the largest lower
    bound to the smallest upper bound. With a larger step, it visits only the values between
    them that have the same remainder as the offset.

    Bounds and values are affine expressions with a divisor: `((c, ((v, k), ...)), d)` means
    `(c + k*v + ...) / d`. Lower bounds are rounded up, and upper bounds are rounded down.

    This function walks through the tree and returns the instances in the order in which
    they run. It covers loops with step 1 and refuses everything else.
    """)


@app.cell
def _(ic, scheduled, show):
    def value(expression, variables):
        constant, terms = expression
        return constant + sum(factor * variables[name] for name, factor in terms)

    def instances(nodes, variables):
        for node in nodes:
            if node.kind == "scan":
                [(lower, upper, _, step, guards)] = node.ranges
                if step != 1 or guards:
                    raise NotImplementedError("a loop with a step or a guard")
                first = max(
                    -(-value(low, variables) // divisor) for low, divisor in lower
                )
                last = min(value(high, variables) // divisor for high, divisor in upper)
                for index in range(first, last + 1):
                    yield from instances(node.body, variables | {node.index: index})
            elif node.kind == "let":
                expression, divisor = node.value
                result = value(expression, variables) // divisor
                yield from instances(node.body, variables | {node.index: result})
            elif node.kind == "call":
                yield node.name, [variables[f"x{axis}"] for axis in range(node.arity)]
            else:
                raise NotImplementedError(node.kind)

    small = scheduled(ic.Set("{ A[i,j] : 0 <= i <= j < 3 }"), "A[i,j] -> [j,i]")
    show(list(instances(small.loop_tree(), {})))
    return (instances,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    The instances are sorted by `j` first and then by `i`, as the schedule says.

    A generator for another language has the same structure. It prints a line for each node
    instead of running it.

    ## Checking hand-written code

    Sets and relations can also check code that Icosa did not generate. A GPU starts threads
    in blocks of equal size. With 4 threads per block, 10 elements need 3 blocks. Thread `t`
    of block `b` computes element `4*b + t`:

    ```c
    int i = 4 * block + thread;
    if (i < 10) y[i] = 2 * x[i];
    ```
    """)


@app.cell
def _(ic, show):
    threads = ic.Set("{ Thread[b,t] : 0 <= b < 3 and 0 <= t < 4 }")
    elements = ic.Relation("{ Thread[b,t] -> y[4b+t] : 4b + t < 10 }").restrict(threads)
    all_elements = ic.Set("{ y[i] : 0 <= i < 10 }")
    idle = (threads - elements.domain()).points()
    show((elements.is_injective(), elements.range() == all_elements, idle))


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    The relation is injective, so no two threads write the same element. Its range contains
    every element. Two threads are idle.

    **Exercise.** The same method can check a memory layout. A memory has four banks, and
    each bank delivers one element per step. The address `a` is in bank `a % 4`. A 4 × 4
    matrix stores `A[i,j]` at `width*i + j`. How many banks contain the first column if
    `width` is 4, 5 or 6?
    """)


@app.cell(hide_code=True)
def _(ic, solution):
    def banks(width):
        first_column = ic.Relation(f"{{ A[i] -> Bank[({width}i) % 4] : 0 <= i < 4 }}")
        return first_column.range().count()

    solution(
        {width: banks(width) for width in (4, 5, 6)},
        "With width 4 the whole column is in one bank, and reading it takes four steps. One "
        "unused element per row spreads it over all four banks. Two unused elements per row "
        "are worse than one.",
    )


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## A complete program

    Now we use everything on the polynomial product. We describe the program, compute its
    dependences, transform its schedule, generate the loops and compare the results.

    First the model from *Modelling a program* and the dependences:
    """)


@app.cell
def _(ic, show):
    domain = ic.Set("{ S[i] : 0 <= i <= 6; T[i,j] : 0 <= i,j <= 3 }")
    original = ic.Relation("{ S[i] -> [0,i,0]; T[i,j] -> [1,i,j] }").restrict(domain)
    facts = ic.Accesses(
        must_writes=ic.Relation("{ S[i] -> Z[i]; T[i,j] -> Z[i+j] }").restrict(domain),
        reads=ic.Relation(
            "{ T[i,j] -> Z[i+j]; T[i,j] -> A[i]; T[i,j] -> B[j] }"
        ).restrict(domain),
        entry=ic.Set("{ A[i] : 0 <= i <= 3; B[i] : 0 <= i <= 3 }"),
        exit=ic.Set("{ Z[i] : 0 <= i <= 6 }"),
    ).analyze(domain, ic.Times(original))
    problem = facts.problem()
    show()
    return domain, original, problem


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    Then the transformation: we reverse `j` and tile both loops of `T`. Icosa checks both
    steps.
    """)


@app.cell
def _(domain, ic, problem, show):
    reversed_j = ic.Relation("{ S[i] -> [0,i,0]; T[i,j] -> [1,i,-j] }").restrict(domain)
    tiled = ic.Schedule.from_map(problem, reversed_j).edit([ic.Edit.tile([1, 2, 2])])
    show(tiled.loops())
    return (tiled,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    Finally the two statements. We run them in the original order and in the new one.
    """)


@app.cell
def _(ic, instances, original, problem, show, tiled):
    A = [1, 2, 3, 4]
    B = [5, 6, 7, 8]

    def execute(schedule):
        Z = [None] * 7
        for name, point in instances(schedule.loop_tree(), {}):
            if name == "S":
                [i] = point
                Z[i] = 0
            else:
                i, j = point
                Z[i + j] += A[i] * B[j]
        return Z

    show((execute(ic.Schedule.from_map(problem, original)), execute(tiled)))


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    Both orders give the same result. For one input this is only a test. The check of the
    dependences covers all inputs.

    This is the whole path: sets and relations describe a program, dependences say which
    orders are safe, a schedule chooses one of them, and code generation turns it into
    loops. Here we chose the schedule by hand. *Scheduling a program* shows how a solver
    finds one. To model your own program, start with its domain, its schedule and its
    accesses.
    """)


@app.cell(hide_code=True)
def _(navigation):
    navigation(12)


if __name__ == "__main__":
    app.run()
