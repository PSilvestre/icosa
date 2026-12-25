import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import figures as f
    import icosa as ic
    import marimo as mo
    import systems
    from classroom import Lesson

    page = Lesson(21)
    return f, ic, mo, page, systems


@app.cell
def _(page):
    page.intro(
        """
    Process photos in batches of width `w`. Assume enough workers to decode
    a whole batch in one tick and resize it in the next. Each photo in flight
    costs 128 MiB. When does a wider batch only waste memory?
    """,
    )


@app.cell
def _(mo):
    mo.md(r"""
    ## Convert a batch width into a cost

    Suppose there are eight photos. Width three gives batches of sizes
    3, 3 and 2. Width four gives 4 and 4. Every batch pays for one decode
    step and one resize step, even if the last batch is short.

    The **ceiling** of N divided by w counts those batches. Compare
    neighbouring widths. Minimise time within 512 MiB, breaking ties in
    favour of less memory. Does the fastest batch overall fit?
    """)


@app.cell
def _(mo):
    control = mo.ui.slider(6, 10, step=1, value=8, show_value=True, label="Photos")
    mo.as_html(control)
    return (control,)


@app.cell
def _(costs, f, systems, winner):
    _n = len(costs)
    _tie = next(w for w in range(2, _n + 1) if costs[w][0] == costs[w - 1][0])
    _ticks, _mib = costs[winner]
    _over = " Both exceed 512 MiB." if costs[_tie - 1][1] > 512 else ""
    f.study(
        "Which batch width wins?",
        systems.frontier(
            costs,
            512,
            across=("Ticks", range(2, 21, 2)),
            up=("MiB", range(128, 1281, 128)),
        ),
        "● On the frontier, no narrower width is as fast. ○ A narrower width ties. "
        "Widths above the dashed line exceed 512 MiB. The ring marks the best choice within budget.",
        f"<b>{_n} photos · w{winner} wins</b> at {_ticks} ticks and {_mib} MiB. "
        f"Widths {_tie - 1} and {_tie} both take {costs[_tie][0]} ticks, "
        f"but width {_tie} costs 128 MiB extra.{_over} The fastest overall, w{_n}, "
        f"takes two ticks and needs {costs[_n][1]} MiB.",
    )


@app.cell
def _(ic, mo):
    batches = {
        w: ic.Set(f"[N] -> {{ Batch[b]: b>=0 and {w}*b<N }}").cardinality()
        for w in range(1, 11)
    }
    mo.md("""
    **Count batch starts.** Batch `b` starts at photo `w*b` and exists
    while that index is below `N`. Even a partial batch costs two ticks.
    For each fixed width, Icosa builds a count we can reuse as N changes.

    ```python
    starts = ic.Set(f"[N] -> {{ Batch[b]: b>=0 and {w}*b<N }}")
    count = starts.cardinality()
    ticks = 2 * count(N=n)
    ```
    """)
    return (batches,)


@app.cell
def _(batches, control, f, ic):
    _n = control.value
    costs = {w: (2 * batches[w](N=_n), 128 * w) for w in range(1, _n + 1)}
    for _width, (_ticks, _mib) in costs.items():
        _sizes = [min(_width, _n - i) for i in range(0, _n, _width)]
        assert (_ticks, _mib) == (2 * len(_sizes), 128 * max(_sizes))
    winner = min((w for w, (_, mib) in costs.items() if mib <= 512), key=costs.get)
    f.inspect_plot(ic.tradeoffs(costs.values(), x_label="ticks", y_label="peak MiB"))
    return costs, winner


@app.cell
def _(mo):
    mo.md("""
    A point **dominates** another if it costs no more on either axis and
    less on at least one. The filled dots form the **Pareto frontier**.
    An open dot directly above a filled dot costs extra memory for the same
    time. These times come from our two-tick model.
    """)


@app.cell
def _(mo):
    mo.md(r"""
    ## Pick a point only after imposing a budget

    For eight photos, widths four and five both take four ticks. The fifth
    slot buys no speed, so width five is dominated. Width eight takes two
    ticks but reserves twice as much as width four. Neither dominates the
    other. A compiler can keep the frontier and postpone that decision
    until it knows how much memory the target machine offers.

    With nine photos, widths three and four both take six ticks. Width
    three wins on memory, 384 versus 512 MiB.
    """)


@app.cell
def _(page):
    page.read(r"""
    To choose one schedule that fits several input sizes, impose a [hard
    memory limit](33_budget.py) and check the worst case.
    """)


@app.cell
def _(mo, winner):
    expected = str(winner)
    answer = mo.ui.radio(
        ["1", "2", "3", "4"],
        label="Which width is fastest within 512 MiB? Break ties with lower memory.",
    )
    mo.as_html(answer)
    return answer, expected


@app.cell
def _(answer, expected, page):
    page.feedback(
        answer.value,
        expected,
        "Four photos fit. Pick the narrowest batch that matches the time of width four.",
        "Discard points above 512 MiB. Compare ticks first, then memory.",
    )


if __name__ == "__main__":
    app.run()
