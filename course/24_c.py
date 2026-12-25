import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import figures as f
    import icosa as ic
    import marimo as mo
    from classroom import Lesson

    page = Lesson(24)
    return f, ic, mo, page


@app.cell
def _(page):
    page.intro(
        """
    A triangular matrix stores one more entry on each row.
    Can a C loop visit exactly the stored entries without an `if` inside the loop?

    We will write a small C emitter for a **fixed** matrix. Its input is
    an Icosa set. We require one contiguous run starting at column zero per row.
    """,
    )


@app.cell
def _(mo):
    mo.md(r"""
    ## Derive a loop bound from a shape

    A rectangular scan would visit every column of every row and then
    reject columns above the diagonal. For a lower triangle the valid
    columns in row 2 are 0, 1 and 2. A loop with an exclusive stop of
    3 visits precisely those entries.

    Green cells are the visits the emitter should produce. The rightmost
    column records the first column it must **exclude**. Change the size
    and check that the shorter rows keep their stops.
    """)


@app.cell
def _(mo):
    control = mo.ui.slider(2, 6, value=4, show_value=True, label="Rows")
    mo.as_html(control)
    return (control,)


@app.cell
def _(widths):
    from diagrams import trace as _trace

    _n = len(widths)
    _trace(
        "Stored columns and the exclusive stop",
        [*range(_n), "Stop"],
        [
            (
                f"Row {i}",
                [j if j < widths[i] else None for j in range(_n)] + [widths[i]],
            )
            for i in range(_n)
        ],
        focus={(i, j) for i in range(_n) for j in range(widths[i])},
    )


@app.cell
def _(control, f, ic, mo):
    triangle = ic.Set("[N] -> { Cell[i,j] : 0 <= j <= i < N }").bind(N=control.value)
    by_row = ic.Relation("{ Cell[i,j] -> ByRow[j,i] }")[triangle]
    widths = {i: count for (i,), count in by_row.histogram(1)}
    mo.show_code(f.inspect_plot(triangle.plot()), position="above")
    return triangle, widths


@app.cell
def _(mo, triangle, widths):
    visits = [(i, j) for i in range(len(widths)) for j in range(widths[i])]
    assert visits == [tuple(coords) for _, coords in triangle.points()]
    _stops = ", ".join(str(widths[i]) for i in range(len(widths)))
    source = f"""void scan(void (*emit)(int, int)) {{
    const int stop[] = {{{_stops}}};
    for (int i = 0; i < {len(widths)}; ++i)
        for (int j = 0; j < stop[i]; ++j)
            emit(i, j);
}}"""
    mo.md(f"**C11 · {len(visits)} visits**\n\n```c\n{source}\n```")
    return source, visits


@app.cell
def _(mo):
    mo.md(r"""
    `histogram(1)` groups points by their **last** coordinate.
    We put the row index last in `ByRow[j,i]` to count columns per row.
    In row $i$, the valid columns form $[0,i+1)$, so the count is also
    the exclusive upper bound. Here `i + 1` could replace the table.
    The table works for irregular row widths too, provided we check the contract.
    """)


@app.cell
def _(mo):
    mo.md(r"""
    ## The obligation behind a fast loop

    A loop that starts at zero and takes one step at a time always
    generates a contiguous prefix. The count alone loses the positions
    of the entries. To justify this emitter, compare the actual visit
    sequence with the points in the original set. For a row with a hole
    we would need a guard, a stride or more than one interval.
    """)


@app.cell
def _(page):
    page.read(r"""
    Try the [strided domain with a missing pixel](02_strides.py) as a
    counterexample. Which assumption about the columns stops being true?
    """)


@app.cell
def _(mo):
    answer = mo.ui.radio(
        ["{0, 1}", "{0, 2}", "Both rows"],
        label="Which pair of column indices would make a count of two an incorrect bound?",
    )
    expected = "{0, 2}"
    mo.as_html(answer)
    return answer, expected


@app.cell
def _(answer, expected, page):
    page.feedback(
        answer.value,
        expected,
        "A count of two emits 0 and 1. The hole at 1 requires a different scan.",
        "Write the two values of j produced by j < 2.",
    )


if __name__ == "__main__":
    app.run()
