import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import figures as f
    import icosa as ic
    import marimo as mo
    from classroom import Lesson

    page = Lesson(23)
    return f, ic, mo, page


@app.cell
def _(page):
    page.intro(
        """
    A suffix sum updates `X[i]` using `X[i+1]`. For four entries,
    should the generated loop visit 0 or 3 first?

    ```python
    for i in reversed(range(N)):
        X[i] = A[i] + (X[i+1] if i+1 < N else 0)
    ```
    """,
    )


@app.cell
def _(mo):
    mo.md(r"""
    ## From a valid order to a loop

    A **suffix sum** at position i adds every input from i to the end.
    Computing from the right reuses a suffix already in memory. With input
    1, 2, 3, 4 the last output is 4. The next is 3 + 4, then 2 + 7 and
    finally 1 + 9.

    A compiler still has to turn an ordering relation into executable loop
    bounds. This step is called **lowering**. Follow the scan to see which
    index the generated loop visits at each step. Each column keeps its
    array index. Step 0 visits the rightmost column.
    """)


@app.cell
def _(mo):
    control = mo.ui.slider(2, 7, value=4, show_value=True, label="Entries")
    mo.as_html(control)
    return (control,)


@app.cell
def _(order, size, sums):
    from diagrams import trace as _trace

    _trace(
        "Array index across · step counts visits",
        range(size),
        [
            ("Input", range(1, size + 1)),
            ("Step", [order.index(i) for i in range(size)]),
            ("Sum", sums),
        ],
        ticks={(2, i): t for t, i in enumerate(order)},
        step=1,
    )


@app.cell
def _(ic, mo):
    problem = ic.Problem.parse("""domain=[N]->{Sum[i]:0<=i<N}
    next={Sum[i+1]->Sum[i]}""")
    schedule = problem.solve()
    problem.check(schedule)
    mo.show_code()
    return (schedule,)


@app.cell
def _(control, f, schedule):
    size = control.value
    plan = schedule.instantiate({"N": size})
    f.inspect_plot(plan.plot())
    return plan, size


@app.cell
def _(mo, schedule, size):
    source = schedule.rust(known={"N": size})
    _loops = schedule.loops(known={"N": size})
    mo.vstack(
        [
            mo.md("""
        The timestamp increases while the **original index decreases**.
        Look for the argument passed to `emit` in the lowered loop.
        """),
            mo.md(f"```text\n{_loops}\n```"),
            mo.accordion(
                {
                    "Generated Rust · schedule.rust(known=…)": mo.md(
                        f"```rust\n{source}\n```"
                    )
                }
            ),
        ]
    )
    return (source,)


@app.cell
def _(mo, plan, size):
    order = [i for step in plan.steps for _, (i,) in step]
    assert order == list(reversed(range(size)))
    _sums = [0] * (size + 1)
    for _i in order:
        _sums[_i] = _i + 1 + _sums[_i + 1]
    sums = _sums[:-1]
    assert sums == [sum(range(i + 1, size + 1)) for i in range(size)]
    mo.md(f"""
    Icosa emits visits to `Sum[i]`. Your callback supplies the arithmetic.
    Replaying the same checked order on inputs 1 through {size} gives
    `{sums}`. Binding `N` specializes the code to this size.
    """)
    return order, sums


@app.cell
def _(mo):
    mo.md(r"""
    ## Who supplies the loop body?

    The generator emits the bounds and the order of the visits. A
    **callback** is the function the loop invokes at each visit. It can
    compute a sum, record a trace or perform a different operation with
    the same input requirements. For the last element it must supply the
    base case itself. Inspect the Rust code to see where iteration
    coordinates cross that boundary.
    """)


@app.cell
def _(page):
    page.read(r"""
    Compare this descending scan with a [triangular scan in C](24_c.py). In
    both, the generated loop must visit exactly the original domain.
    Inspect the [instructions behind the printed scan](76_scans.py).
    """)


@app.cell
def _(mo):
    answer = mo.ui.radio(
        [
            "The first index must be zero",
            "The visit order stays the same",
            "The order must reverse",
        ],
        label="If every input doubles but the dependencies stay fixed, what changes in this scan?",
    )
    expected = "The visit order stays the same"
    mo.as_html(answer)
    return answer, expected


@app.cell
def _(answer, expected, page):
    page.feedback(
        answer.value,
        expected,
        "Only the callback sees input values. The dependency still points from i+1 to i.",
        "Which quantities appear in the domain or the next rule?",
    )


if __name__ == "__main__":
    app.run()
