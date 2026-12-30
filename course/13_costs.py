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
    # 13. Choosing a schedule by cost

    The goals of a solver describe short distances and parallel loops. They do not describe
    how much memory a program needs or how long it runs. This notebook measures these costs
    for complete schedules and chooses the cheapest one. It also shows how to improve a
    given schedule and how to save a problem.
    """)


@app.cell
def _(show):
    import json

    import icosa as ic

    show()
    return ic, json


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Comparing schedules

    We use the polynomial product from *Memory*. `S` sets an element to zero, `T` adds a
    product to it and `E` sends it. We know two legal schedules: one sends everything at the
    end, the other one runs by diagonals and sends each element as soon as it is finished.
    """)


@app.cell
def _(ic, show):
    product = ic.Set(
        "{ S[i] : 0 <= i <= 6; T[i,j] : 0 <= i,j <= 3; E[k] : 0 <= k <= 6 }"
    )
    at_the_end = ic.Relation(
        "{ S[i] -> [0,i,0]; T[i,j] -> [1,i,j]; E[k] -> [2,k,0] }"
    ).restrict(product)
    by_diagonal = ic.Relation(
        "{ S[i] -> [i,0,0]; T[i,j] -> [i+j,1,i]; E[k] -> [k,2,0] }"
    ).restrict(product)
    facts = ic.Accesses(
        must_writes=ic.Relation("{ S[i] -> Z[i]; T[i,j] -> Z[i+j] }").restrict(product),
        reads=ic.Relation("{ T[i,j] -> Z[i+j]; E[k] -> Z[k] }").restrict(product),
    ).analyze(product, ic.Times(at_the_end))
    sums = ic.Problem(product, [ic.Rule.before("flow", facts.raw)])
    show()
    return at_the_end, by_diagonal, sums


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    `rank` compares schedules. It takes one JSON text and returns another one. The text
    contains

    - the problem, which `Case` writes as JSON,
    - the **machine**, which says how the program runs,
    - the **tiers**, a list of costs. The first cost decides. A later one only decides
      between schedules that are equal in all costs before it.
    - the call: here `rank` with the candidates.
    """)


@app.cell
def _(ic, json, show):
    def run(problem, machine, cost, call):
        request = {
            "format": 1,
            "icosa": ic.__version__,
            "problem": json.loads(ic.Case(problem).to_json())["problem"],
            "context": "{ [] }",
            "machine": machine,
            "storage": None,
            "tiers": [{"worst": cost}],
            "request_limit": None,
            "workspace_limit": None,
            "call": call,
        }
        return json.loads(ic.rank(json.dumps(request)))

    def candidate(name, times):
        return {"name": name, "source": {"schedule_map": str(times)}}

    show()
    return candidate, run


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    `context` gives the values of the parameters. This problem has none. `storage` can
    describe the memory in more detail. We do not need it here.

    The first machine is `serial`: it runs one instance after the other. `outputs` lists the
    statements that compute a value, its size in bytes, and the rules that contain its
    readers. The cost `slot_peak` is the largest number of bytes that are live at the same
    time.
    """)


@app.cell
def _(at_the_end, by_diagonal, candidate, run, show, sums):
    def serial(statements, budget):
        outputs = [
            {"producer": name, "bytes": {"linear": ["8", []]}, "reads": ["flow"]}
            for name in statements
        ]
        slots = {"budget": budget, "outputs": outputs}
        return {"serial": {"limit": 1000, "costs": {}, "slots": slots}}

    def compare(budget):
        candidates = [
            candidate("at the end", at_the_end),
            candidate("by diagonal", by_diagonal),
        ]
        return run(
            sums,
            serial("ST", budget),
            "slot_peak",
            {"rank": {"candidates": candidates}},
        )

    report = compare(None)
    show(
        (report["winner"], {c["name"]: c["scores"] for c in report["candidates"]}),
    )
    return compare, serial


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    The numbers are the same as in *Memory*: 64 and 16 bytes. Icosa writes numbers
    as text, because many JSON readers round large integers.

    `rank` checks every candidate against all rules of the problem before it measures it.
    An illegal schedule can therefore never win.

    ## A limit is not a cost

    A machine has a fixed amount of memory. `budget` sets this limit. A schedule that
    needs more cannot win, however good its costs are. `excess` tells how many bytes are
    missing.
    """)


@app.cell
def _(compare, show):
    def excess(budget):
        report = compare(budget)
        return report["winner"], {c["name"]: c["excess"] for c in report["candidates"]}

    show(excess("32"))
    return (excess,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    **Exercise.** What is the winner with a budget of 15 bytes?
    """)


@app.cell(hide_code=True)
def _(excess, solution):
    solution(
        excess("15"),
        "There is none. Both schedules need more than 15 bytes. Always look at `winner` before "
        "you use a schedule from a report.",
    )


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Time against memory

    A program processes 8 blocks of data. `L[i]` loads block `i` from a disk and `P[i]`
    processes it. While one block is processed, the next ones can already be loaded. Every
    loaded block needs a buffer.

    With `k` buffers, block `i + k` uses the same buffer as block `i`. So `L[i+k]` has to
    wait until `P[i]` has finished. This is an anti dependence.
    """)


@app.cell
def _(ic, show):
    blocks = ic.Set("{ L[i] : 0 <= i < 8; P[i] : 0 <= i < 8 }")

    def pipeline(k):
        data = ic.Relation("{ L[i] -> P[i] }").restrict(blocks)
        reuse = ic.Relation(f"{{ P[i] -> L[i+{k}] }}").restrict(blocks, blocks)
        rules = [ic.Rule.before("data", data), ic.Rule.before("reuse", reuse)]
        return ic.Problem(blocks, rules)

    show()
    return blocks, pipeline


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    The second machine is `timed`. It can run several instances at the same time. Every
    instance has a duration and occupies a part of a resource. Here a load takes 4 units of
    time and a processing step takes 2. There is one processor, and two loads can run at the
    same time.

    The simulation follows the order of the schedule. It starts each instance as soon as
    the instances that it depends on have finished and its resource is free. `makespan` is
    the time at which the last instance ends.
    """)


@app.cell
def _(blocks, candidate, ic, pipeline, run, show):
    in_order = ic.Relation("{ L[i] -> [i,0]; P[i] -> [i,1] }").restrict(blocks)

    def duration(k, loads=2):
        resources = {
            "capacities": {"disk": loads, "processor": 1},
            "tasks": {
                "L": {"duration": 4, "demands": {"disk": 1}},
                "P": {"duration": 2, "demands": {"processor": 1}},
            },
            "overrides": [],
        }
        report = run(
            pipeline(k),
            {"timed": {"limit": 1000, "resources": resources}},
            "makespan",
            {"rank": {"candidates": [candidate("in order", in_order)]}},
        )
        return int(report["candidates"][0]["scores"][0])

    show({k: duration(k) for k in range(1, 6)})
    return (duration,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    With one buffer nothing overlaps: 8 times 4 + 2. With three buffers the processor never
    waits after the first load: 4 + 8 times 2. More buffers cannot improve this.

    We plot the number of buffers against the time.
    """)


@app.cell
def _(duration, ic, show):
    show(
        ic.tradeoffs(
            ((duration(k), k) for k in range(1, 6)), x_label="time", y_label="buffers"
        )
    )


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    A choice is **dominated** if another one is at least as good in both costs and better in
    one of them. The open points are dominated: 4 and 5 buffers need more memory than 3 and
    are not faster. The filled points form the **Pareto frontier**. Which of them is best
    depends on how much memory the machine has.

    The simulation only knows the durations that you give it. It does not predict the
    running time on a real machine.

    **Exercise.** Now only one load can run at a time. How many buffers are useful?
    """)


@app.cell(hide_code=True)
def _(duration, solution):
    solution(
        {k: duration(k, loads=1) for k in range(1, 6)},
        "The answer is 2. The disk is now the bottleneck. With two buffers it never waits: 8 loads take 32 units, "
        "and the last block is processed in 2 more. A third buffer would only hold a block that "
        "nobody needs yet.",
    )


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Improving a schedule

    `rank` only compares the schedules that you give it. `improve` starts with one schedule,
    the **seed**, and changes it step by step. A change fuses two loops, splits a loop,
    interchanges two loops or shifts a statement, for example. Icosa checks each new
    schedule and keeps it if it is better.

    The seed is the split loop from *Memory*: all `W` run before all `U`. Only one value of
    8 bytes may be live.
    """)


@app.cell
def _(candidate, ic, run, serial, show):
    loop = ic.Set("{ W[i] : 0 <= i < 4; U[i] : 0 <= i < 4 }")
    flow = ic.Relation("{ W[i] -> U[i] }").restrict(loop)
    values = ic.Problem(loop, [ic.Rule.before("flow", flow)])

    def improve(times, attempts):
        seed = candidate("seed", ic.Relation(times).restrict(loop))
        return run(
            values,
            serial("W", "8"),
            "slot_peak",
            {"improve": {"seed": seed, "search": {"attempts": attempts}}},
        )

    better = improve("{ W[i] -> [0,i]; U[i] -> [1,i] }", 10)
    show((better["initial"]["scores"], better["best"]["scores"]))
    return better, improve, values


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    The memory falls from 32 to 8 bytes. We turn the result into a schedule and print its
    loops. `from_map` checks it once more.
    """)


@app.cell
def _(better, ic, show, values):
    found = ic.Relation(better["best"]["candidate"]["source"]["schedule_map"])
    show(ic.Schedule.from_map(values, found).loops())


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    `improve` has fused the two loops. `trials` in the report lists every change it tried.

    `attempts` limits the number of changes. The search is local: it stops when no single
    change, and no pair of changes, helps. A better schedule may still exist.

    **Exercise.** In another seed the second loop runs backwards: `U[i] -> [1,-i]`. Does
    `improve` find a schedule that needs 8 bytes in 200 attempts?
    """)


@app.cell(hide_code=True)
def _(improve, solution):
    backwards = improve("{ W[i] -> [0,i]; U[i] -> [1,-i] }", 200)
    solution(
        (backwards["winner"], backwards["best"]["scores"]),
        "No. Fusing the two loops is now illegal, because `U[1]` would run before `W[1]`. The second "
        "loop has to be reversed first, and this is not one of the changes that `improve` tries. "
        "The result depends on the seed.",
    )


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Saving a problem

    A `Case` holds a problem, a solver and limits for the search. `to_json` writes it as
    text and `from_json` reads it. You can use it to repeat a search elsewhere, or to report
    an error without the program that caused it.
    """)


@app.cell
def _(ic, pipeline, show):
    case = ic.Case(pipeline(2), "pluto", limit=100_000)
    again = ic.Case.from_json(case.to_json())
    show(again.solve().map() == case.solve().map())
    return (case,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    A case does not contain the schedule. Another version of Icosa may find a different one.
    To keep a schedule, save the schedule itself. `Schedule.from_json` does not search, but
    it checks all rules again.

    **Exercise.** We save a schedule of the pipeline. In the text we turn both rules around, so
    that they demand the opposite order. What happens when we read it?
    """)


@app.cell(hide_code=True)
def _(case, ic, json, solution):
    edited = json.loads(case.solve().to_json())
    for rule in edited["problem"]["rules"]:
        rule["pairs"] = str(ic.Relation(rule["pairs"]).T)
    try:
        ic.Schedule.from_json(json.dumps(edited))
        message = "accepted"
    except ic.Error as error:
        message = str(error)
    solution(
        message,
        "Icosa rejects it. The stored order no longer satisfies the rules, so an edited file "
        "cannot bypass the check.",
    )


@app.cell(hide_code=True)
def _(navigation):
    navigation(13)


if __name__ == "__main__":
    app.run()
