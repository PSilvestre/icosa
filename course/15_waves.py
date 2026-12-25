import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import figures
    import icosa as ic
    import marimo as mo
    import schedules
    from classroom import Lesson

    page = Lesson(15)
    return figures, ic, mo, page, schedules


@app.cell
def _(page):
    page.intro(
        """
    Each grid cell takes one tick and waits for its upper and left neighbours when present.
    With enough workers, `A[0,1]` and `A[1,0]` can start together after `A[0,0]`.
    How fast can the whole square finish?
    """,
    )


@app.cell
def _(mo):
    mo.md(r"""
    ## Watch the ready set advance

    Imagine filling a table where each interior entry adds the value above
    to the value on its left. Give the top and left edges just the neighbours
    that exist. Only the origin is ready at first. Once it finishes, two
    entries become ready without waiting for one another.

    The number in each square is its earliest start step. Count how many
    squares share each number and compare your counts with the bars.
    In the notebook, press Play to follow the wave. Dark green marks
    active work, pale green marks completed work and dots mark waiting
    cells. Try dropping the left input. How many cells can start at once?
    """)


@app.cell
def _(mo):
    control = mo.ui.slider(2, 5, step=1, value=4, show_value=True, label="Grid side n")
    mo.as_html(control)
    return (control,)


@app.cell
def _(mo):
    left = mo.ui.checkbox(value=True, label="Also wait for the left neighbour")
    mo.as_html(left)
    return (left,)


@app.cell
def _(arrivals, left, n, schedules):
    schedules.waves(n, arrivals, left.value)


@app.cell
def _(control, ic, left):
    n = control.value
    _grid = ic.Set("[N] -> { A[i,j] : 0 <= i < N and 0 <= j < N }").bind(N=n)
    _edges = ic.Relation("{ A[i,j] -> A[i+1,j] }")
    if left.value:
        _edges = _edges | ic.Relation("{ A[i,j] -> A[i,j+1] }")
    _problem = ic.Problem(_grid, _edges)
    waves = _problem.wavefronts()
    assert waves.guarantees(_edges.restrict(_grid, _grid))
    arrivals = {tuple(p): t for t, step in enumerate(waves.steps) for _, p in step}
    assert arrivals == {
        (i, j): i + j if left.value else i for i in range(n) for j in range(n)
    }
    return arrivals, n, waves


@app.cell
def _(left, mo):
    _path = (
        "Trace a path along the top row and down the last column. "
        "Those `2*n - 1` cells must run one after another."
        if left.value
        else "Trace any column from top to bottom. Those `n` cells must run in order, "
        "but separate columns never have to wait for each other."
    )
    mo.md(f"""
    A *wavefront* contains all cells ready at the start of one tick.
    `problem.wavefronts()` takes the ready cells together and then releases
    their successors. With both inputs each wave follows a diagonal.
    With only the input from above each wave fills a row.

    {_path}
    """)


@app.cell
def _(figures, waves):
    figures.inspect_plot(waves.plot())


@app.cell
def _(mo):
    mo.md(r"""
    ## Separate work from elapsed time

    The **work** is the number of cell updates. The **critical path**
    is a longest chain of dependent updates. A worker cannot shorten a
    dependency chain by sharing it with another worker. A square of side
    four has 16 updates. With both inputs its critical path has seven
    updates. With only the input from above it has four. The wave schedule
    attains that lower bound if enough workers are available. Fewer workers
    may have to split a wave over multiple ticks.
    """)


@app.cell
def _(page):
    page.read(r"""
    Simultaneous work may need simultaneous storage. Compare the width of each
    wave with the [number of live buffers](18_memory.py) in a pipeline.
    """)


@app.cell
def _(mo, waves):
    answer = mo.ui.radio(
        ["2", "3", "4", "5"],
        label="How many workers are needed to run the widest wave in one tick?",
    )
    expected = str(max(len(step) for step in waves.steps))
    mo.as_html(answer)
    return answer, expected


@app.cell
def _(answer, expected, left, page):
    page.feedback(
        answer.value,
        expected,
        "The widest wave has one cell per column. Each needs a worker for that tick.",
        "Count the cells where i+j equals n−1." if left.value else "Count the top row.",
    )


if __name__ == "__main__":
    app.run()
