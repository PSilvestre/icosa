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
    # 6. Scheduling a program

    A **scheduler** searches for a schedule that respects all dependences. It can also take
    goals into account, such as a short distance between two instances or a parallel loop.

    We use the polynomial product again.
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
    problem = facts.problem()
    show()
    return facts, problem


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Solving a problem

    `solve` returns a legal schedule.
    """)


@app.cell
def _(problem, show):
    found = problem.solve()
    show(found.loops())
    return (found,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    The first loop runs `S` together with the products with `i = 0`. The second one runs the
    other products. `j` runs backwards everywhere. This is the reversal from *Loop
    transformations*, which allows tiling:
    """)


@app.cell
def _(found, show):
    show(found.bands())


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    The schedule has one permutable band with two loops. The outer loop is serial and the
    inner one is parallel. `carried_dependence` explains this. It returns a dependence that
    the loop carries, or `None` if the loop is parallel.
    """)


@app.cell
def _(found, show):
    show([found.carried_dependence(level) for level in range(2)])


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    The solver was only asked for a legal schedule. This one is legal, but its outer loop is
    not parallel. To get a better schedule, we have to say what we want.

    ## Goals

    A rule made with `Rule.before` must hold. `facts.problem()` creates three of them:
    `RAW`, `WAR` and `WAW`. `Rule.near` is a goal: the solver tries to keep the time between
    the two instances of each pair short.

    We ask for a short time between writing and reading `Z`. The value is then more likely
    to be in the cache when it is read.
    """)


@app.cell
def _(facts, ic, show):
    near = facts.problem([ic.Rule.near("reuse", facts.raw)])
    close = near.solve()
    show(close.map().simplify())
    return close, near


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    The names `u`, `v`, `w`, `b3` and `b4` stand for the five entries of a time: `S[i] ->
    [i,0,0,i,0]` and `T[i,j] -> [i+j,i,1,i,j]`. The first two entries are loops. The third
    one puts `S` before `T`. The last two repeat the loop variables, so that every instance
    has its own time.

    The first loop runs over the diagonals `i + j`. Each iteration contains `S[k]` and all
    products that are added to `Z[k]`. No dependence leaves an iteration, so the outer loop
    is parallel.
    """)


@app.cell
def _(close, found, show):
    def parallel(schedule):
        levels = len(schedule.bands()[0].coincident)
        return [schedule.is_parallel(level) for level in range(levels)]

    show((parallel(found), parallel(close)))


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    Goals often contradict each other. In the next problem `U[0]` to `U[3]` run one after
    the other. `V` has no dependences, but we want it close to the first and to the last
    `U`.
    """)


@app.cell
def _(ic, show):
    chain = ic.Problem(
        ic.Set("{ U[i] : 0 <= i < 4; V[] }"),
        [
            ic.Rule.before("chain", ic.Relation("{ U[i] -> U[i+1] : 0 <= i < 3 }")),
            ic.Rule.near("first", ic.Relation("{ U[0] -> V[] }")),
            ic.Rule.near("last", ic.Relation("{ U[3] -> V[] }")),
        ],
    )
    show()
    return (chain,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    A **tier** is a group of goals with the same priority. The solver looks at the second
    tier only to decide between schedules that are equally good for the first. The numbers
    are weights. They compare goals within one tier. `ic.Solver.pluto(...)` is the default
    solver with options. *Inside the scheduler* explains how it works.
    """)


@app.cell
def _(chain, ic, show):
    def with_priority(first, second):
        goals = ic.Goals().tier({first: 1}).tier({second: 100})
        return chain.solve(ic.Solver.pluto(goals=goals))

    show(with_priority("last", "first").loops())
    return (with_priority,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    `V` runs next to `U[3]`. The large weight in the second tier changes nothing.

    `Goals.parallel` asks for a distance of zero, which is what a parallel loop needs. For
    the product, `ic.Goals().parallel({"RAW": 1})` leads to the same map as `near`.

    **Exercise.** Where does `V` run with the opposite priority?
    """)


@app.cell(hide_code=True)
def _(solution, with_priority):
    solution(
        with_priority("first", "last").loops(),
        "Next to `U[0]`. The first tier only accepts this place, so the second tier has no choice left.",
    )


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Fusion

    A solver also decides which statements share a loop. `fusion="joint"` keeps them
    together. `"separate"` gives each statement its own loop, unless statements depend on
    each other in both directions. With `"auto"`, the default, Icosa decides.
    """)


@app.cell
def _(ic, near, show):
    separate = near.solve(ic.Solver.pluto(fusion="separate"))
    show(separate.loops())


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    Fusion keeps the zero and the first product close together in time. Separate loops are
    simpler and need no conditions. Here the order is also the one of the original program.

    **Exercise.** `P` computes an element that `Q` reads. Solve the problem with `"joint"`
    and with `"separate"`. How many iterations of its loop pass between `P[0]` and `Q[0]`?

    ```c
    P:  x[i] = f(i);        // 0 <= i < 4
    Q:  y[i] = g(x[i]);     // 0 <= i < 4
    ```
    """)


@app.cell(hide_code=True)
def _(ic, solution):
    stages = ic.Problem(
        ic.Set("{ P[i] : 0 <= i < 4; Q[i] : 0 <= i < 4 }"),
        ic.Relation("{ P[i] -> Q[i] : 0 <= i < 4 }"),
    )
    solution(
        "\n\n".join(
            stages.solve(ic.Solver.pluto(fusion=fusion)).loops()
            for fusion in ("joint", "separate")
        ),
        "None with `joint`, because both run in iteration 0. With `separate`, `P[1]`, `P[2]` "
        "and `P[3]` run in between.",
    )


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Wavefronts

    For a problem of a fixed size, `wavefronts` computes the earliest step in which each
    instance can run. All instances of one step can run at the same time.

    Every instance of this grid needs its left and its lower neighbour.
    """)


@app.cell
def _(ic, show):
    grid = ic.Set("{ G[i,j] : 0 <= i,j < 4 }")
    neighbours = ic.Relation("{ G[i,j] -> G[i+1,j]; G[i,j] -> G[i,j+1] }").restrict(
        grid, grid
    )
    steps = ic.Problem(grid, neighbours).wavefronts().steps
    show(steps[:3])


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    Step `k` contains the diagonal `i + j = k`. The number of steps is the length of the
    longest chain of dependences. No schedule can need fewer steps.

    **Exercise.** `M[i,j]` holds the maximum of the elements `i` to `j` of an array. It is
    computed from two shorter ranges:

    ```c
    M[i][j] = max(M[i+1][j], M[i][j-1]);     // i < j
    ```

    For an array with 5 elements, how many entries can be computed in each step?
    """)


@app.cell(hide_code=True)
def _(ic, solution):
    ranges = ic.Set("{ M[i,j] : 0 <= i <= j < 5 }")
    shorter = ic.Relation("{ M[i,j] -> M[i-1,j]; M[i,j] -> M[i,j+1] }").restrict(
        ranges, ranges
    )
    solution(
        [len(step) for step in ic.Problem(ranges, shorter).wavefronts().steps],
        "A range depends only on shorter ranges. So each step computes all ranges of one "
        "length: five of length 1, four of length 2, and so on.",
    )


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Cycles

    If the rules contradict each other, no schedule exists.
    """)


@app.cell
def _(ic, show):
    cycle = ic.Problem(
        ic.Set("{ P[]; Q[]; R[] }"),
        [
            ic.Rule.before("pq", ic.Relation("{ P[] -> Q[] }")),
            ic.Rule.before("qr", ic.Relation("{ Q[] -> R[] }")),
            ic.Rule.before("rp", ic.Relation("{ R[] -> P[] }")),
            ic.Rule.before("pr", ic.Relation("{ P[] -> R[] }")),
        ],
    )

    def failure(action):
        try:
            action()
        except ic.Error as error:
            return f"{type(error).__name__}: {error}"

    show(failure(cycle.solve))
    return cycle, failure


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    `Stalled` only says that this solver found nothing. `diagnose_cycle` returns a cycle of
    rules, which proves that no schedule exists. It returns `None` if there is no cycle.
    """)


@app.cell
def _(cycle, show):
    show(cycle.diagnose_cycle().witnesses)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    **Exercise.** Which single rule must be removed so that a schedule exists?
    """)


@app.cell(hide_code=True)
def _(cycle, ic, solution):
    def has_cycle_without(name):
        rules = [rule for rule in cycle.rules if rule.name != name]
        return ic.Problem(cycle.domain, rules).diagnose_cycle() is not None

    solution(
        [name for name in ("pq", "qr", "rp", "pr") if not has_cycle_without(name)],
        "`rp`. There are two cycles: `P, Q, R` and `P, R`. Only `rp` belongs to both.",
    )


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    Some cycles exist only for certain sizes. `analyze_cycle` searches all values of the
    parameters. If the search becomes too expensive, the `kind` of the result is
    `"inconclusive"`.
    """)


@app.cell
def _(ic, show):
    ring = ic.Problem(
        ic.Set("[N] -> { U[i] : 0 <= i < N }"),
        [
            ic.Rule.before(
                "down", ic.Relation("[N] -> { U[i] -> U[i-1] : 1 <= i < N }")
            ),
            ic.Rule.before("ends", ic.Relation("[N] -> { U[0] -> U[N-1] : N >= 3 }")),
        ],
    )
    show(ring.analyze_cycle().witnesses)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    For `N = 3` the rules form a cycle. For `N = 2` the second rule has no pairs, so there
    is none.

    ## When a solver finds nothing

    A solver can fail although a schedule exists, because it searches only a certain
    **family** of schedules. The solver `"shared"` uses the same formula for all statements,
    plus an offset for each. By default this formula is the first loop variable, so it
    cannot reverse a loop.
    """)


@app.cell
def _(failure, ic, show):
    backwards = ic.Problem(
        ic.Set("{ U[i] : 0 <= i < 3 }"),
        ic.Relation("{ U[i] -> U[i-1] : 1 <= i < 3 }"),
    )
    show(failure(lambda: backwards.solve("shared")))
    return (backwards,)


@app.cell
def _(backwards, show):
    show((backwards.diagnose_cycle(), backwards.solve().loops()))


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    `Exhausted` means that none of the schedules it tried is legal. There is no cycle, and
    the default solver `"pluto"` finds the reversal.

    So there are three different answers:

    | Answer | Meaning |
    |:--|:--|
    | A cycle | No schedule exists |
    | `Exhausted` | The solver tried all schedules of its family, and none is legal |
    | `Stalled`, `Limit` | The solver gave up. A schedule may exist |

    `Limit` appears if a solve needs more work than allowed. `Request` sets this limit:
    """)


@app.cell
def _(failure, ic, problem, show):
    request = ic.Request(limit=10)
    show(failure(lambda: request.run(problem.solve)))


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    *Inside the scheduler* explains how the solvers `"pluto"` and `"feautrier"` find their
    schedules.
    """)


@app.cell(hide_code=True)
def _(navigation):
    navigation(6)


if __name__ == "__main__":
    app.run()
