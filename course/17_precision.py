import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import figures as f
    import icosa as ic
    import marimo as mo
    from classroom import Lesson

    page = Lesson(17)
    return f, ic, mo, page


@app.cell
def _(page):
    page.intro(
        """
    A running sum adds `X[i]` at even positions and carries the old sum
    forward at odd ones. Start at zero and request only `Sum[3]`.
    If analysis runs out of work budget, which loads can we still skip?
    """,
    )


@app.cell
def _(mo):
    mo.md(r"""
    ## Follow the recurrence by hand

    A **recurrence** uses an earlier result of the same computation.
    Here each position reads the previous sum, but only even positions
    read an input. An analysis budget limits how much work the compiler
    can spend following the chain.

    ```python
    total = 0
    for i in range(8):
        if i % 2 == 0:
            total += X[i]
        Sum[i] = total
    ```

    Start at position 3 and walk left. A circle below is on this path or
    supplies a value on it. A plus marks extra work kept when the analysis
    cannot prove that dropping it is safe.
    """)


@app.cell
def _(mo):
    control = mo.ui.checkbox(
        value=False, label="Give the recurrence a zero work budget"
    )
    mo.as_html(control)
    return (control,)


@app.cell
def _(result):
    from diagrams import trace as _trace

    _kept = {(name, j) for name, [j] in result.points.points()}
    _exact = {("Sum", j) for j in range(4)} | {("X", 0), ("X", 2)}
    _trace(
        "Necessary and precautionary work",
        range(8),
        [
            (
                name,
                [
                    "●" if (name, i) in _exact else "+" if (name, i) in _kept else None
                    for i in range(8)
                ],
            )
            for name in ["Sum", "X"]
        ],
        focus={
            (r, i)
            for r, name in enumerate(["Sum", "X"])
            for i in range(8)
            if (name, i) in _exact
        },
    )


@app.cell
def _(control, ic, mo):
    domain = ic.Set("{ Sum[i]:0<=i<8; X[i]:0<=i<8 }")
    _reads = ic.Relation("{ Sum[i]->Sum[i-1]; Sum[i]->X[i]: i%2=0 }")
    _graph = ic.Demand(domain, _reads)
    _seed = ic.Set("{ Sum[3] }")
    result = _graph.solve(_seed, budget=0 if control.value else 65_536)
    _exact = ic.Set("{ Sum[i]:0<=i<=3; X[0]; X[2] }")
    _cover = ic.Set("{ Sum[i]:0<=i<8; X[i]:0<=i<8 and i%2=0 }")
    assert result.points == (_cover if control.value else _exact)
    assert result.is_exact == (not control.value)
    mo.md("""
    `Sum[i] → Sum[i-1]` revisits the same statement at smaller indices.
    Icosa may need several steps to prove where this recurrence stops.
    Try both budgets and compare the retained even and odd inputs.

    ```python
    result = ic.Demand(domain, reads).solve(seed, budget=budget)
    result.status("Sum"), result.status("X")
    ```
    """)
    return domain, result


@app.cell
def _(domain, f, result):
    f.inspect_plot(result.plot(domain=domain))


@app.cell
def _(mo, result):
    mo.md(f"""
    **Sum** is `{result.status("Sum")}` and **X** is `{result.status("X")}`.
    An **exact** result identifies precisely the required points. With a zero
    local budget, **unknown** keeps every Sum. Following their reads gives a
    **cover** of X. It includes every necessary load and may include extras.
    Odd indices still fail the read guard.
    """)


@app.cell
def _(mo):
    mo.md(r"""
    ## What can a compiler safely remove?

    A **cover** contains every needed point. A point outside the cover is
    safe to omit. Membership alone does not establish that the point is
    necessary. In this example even a coarse answer still knows the guard
    on input reads. It eliminates odd loads without solving the recurrence.
    The budget affects the quality of the proof, never the meaning of the sum.
    """)


@app.cell
def _(page):
    page.read(r"""
    A [search limit](31_search.py) can also interrupt schedule construction.
    Which conclusions can we still draw when the limit is reached?
    """)


@app.cell
def _(control, mo):
    expected = "Kept as a precaution" if control.value else "Eliminated"
    answer = mo.ui.radio(
        ["Proved necessary", "Kept as a precaution", "Eliminated"],
        label="What happened to the load at X[6] in this run?",
    )
    mo.as_html(answer)
    return answer, expected


@app.cell
def _(answer, expected, page):
    page.feedback(
        answer.value,
        expected,
        "Sum[3] uses X[0] and X[2]. Keeping all sums also retains the load for Sum[6].",
        "Trace the recurrence from index 3, then compare that path with the retained sums.",
    )


if __name__ == "__main__":
    app.run()
