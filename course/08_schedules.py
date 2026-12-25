import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import figures
    import icosa as ic
    import marimo as mo
    from classroom import Lesson

    page = Lesson(8)
    return figures, ic, mo, page


@app.cell
def _(page):
    page.intro(
        """
    Compute a running total with `X[i] += X[i-1]` for `i > 0`.
    Call the initial write `A[0]` and the updates `A[1]` through `A[3]`.
    If their timestamps are `[0, 2, t, 6]`, how far can you move the middle update?
    """,
    )


@app.cell
def _(mo):
    mo.md(r"""
    ## Make a clock for a running sum

    Start with `[2, 3, 5, 7]`. After the first update the second entry
    is 5. The next update needs this new 5 to make 10. Running it early
    would give 8 instead. These reads impose a chain of three required edges.

    Assign each visit a **logical time**. The numbers decide order, not
    duration. Subtract the time at the tail of each arrow from the time at
    its head. In this single-coordinate schedule every difference must be
    positive. A zero is a tie. A negative value reverses the arrow.
    """)


@app.cell
def _(mo):
    control = mo.ui.slider(
        1, 7, step=1, value=4, show_value=True, label="Time t for A[2]"
    )
    mo.as_html(control)
    return (control,)


@app.cell
def _(control):
    from diagrams import trace as _trace

    _t = control.value
    _gaps = [2, _t - 2, 6 - _t]
    _trace(
        "Move the time of A[2] between its neighbours",
        [f"A[{i}]" for i in range(4)],
        [("Time", [0, 2, _t, 6]), ("From previous", [None, *_gaps])],
        focus={(0, 2)},
        errors={(1, i + 1) for i, d in enumerate(_gaps) if d <= 0},
    )


@app.cell
def _(control, ic, mo):
    _sites = ic.Set("{ A[i] : 0 <= i < 4 }")
    _next = ic.Relation("{ A[i] -> A[i+1] }").restrict(_sites, _sites)
    clock = ic.Relation(
        f"{{ A[0] -> [0]; A[1] -> [2]; A[2] -> [{control.value}]; A[3] -> [6] }}"
    )
    missing = _next - clock.lex_less_than(clock)
    problem = ic.Problem(_sites, _next)
    mo.show_code()
    return clock, missing, problem


@app.cell
def _(clock, control, missing, mo, problem):
    assert missing.is_empty() == (2 < control.value < 6)
    _result = "Legal. Every update sees its input."
    if missing.is_empty():
        problem.check(clock)
    else:
        (_a, [_i]), (_b, [_j]) = missing.pairs()[0]
        _result = f"Illegal. A[{_i}] must run strictly before A[{_j}]."
    mo.md(f"""
    **{_result}** In the notebook’s full graph, follow A[2] to time {control.value}.
    Compare its position with the times of A[1] and A[3].
    A schedule assigns one timestamp to every iteration.
    For a tuple of times, compare coordinates from left to right until they differ.
    This is *lexicographic order*.

    `clock.lex_less_than(clock)` collects the pairs in strict time order.
    Subtracting these pairs from the required edges exposes ties and reversals.
    """)


@app.cell
def _(clock, figures):
    figures.inspect_plot(clock.plot())


@app.cell
def _(mo):
    mo.md(r"""
    ## Read a failed check

    The expression `next − before` asks for a required arrow missing from
    the proposed order. At time 6 the final update ties with its producer.
    At time 7 it runs first. Both clocks fail, for different reasons. In a
    multi-coordinate schedule we could resolve a tie with another coordinate.
    We could never repair an earlier reversal that way.
    """)


@app.cell
def _(page):
    page.read(r"""
    The first failed arrow rules out one choice of time. A [cycle of required
    arrows](22_conflicts.py) would rule out every choice. Can you draw one
    here?
    """)


@app.cell
def _(mo):
    answer = mo.ui.radio(
        ["2", "3", "4", "5"],
        label="How many integer choices for t keep this schedule legal?",
    )
    expected = "3"
    mo.as_html(answer)
    return answer, expected


@app.cell
def _(answer, expected, page):
    page.feedback(
        answer.value,
        expected,
        "Times 3, 4 and 5 all work. The gaps between timestamps can vary.",
        "Try 2 and 6. Does sharing a timestamp with a neighbour preserve strict order?",
    )


if __name__ == "__main__":
    app.run()
