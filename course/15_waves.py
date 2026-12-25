import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import icosa as ic
    import marimo as mo
    from classroom import Lesson

    page = Lesson(15)
    return ic, mo, page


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
    active work, pale green marks completed work and grey cells wait.
    """)


@app.cell
def _(mo):
    control = mo.ui.slider(2, 5, step=1, value=4, show_value=True, label="Grid side n")
    mo.as_html(control)
    return (control,)


@app.cell
def _(n, waves):
    from diagrams import trace as _trace

    _tick = {tuple(p): t for t, step in enumerate(waves.steps) for _, p in step}
    _trace(
        "Parallel steps from Icosa",
        range(n),
        [(f"Row {i}", [_tick[i, j] for j in range(n)]) for i in range(n)],
        ticks=_tick,
    )


@app.cell
def _(control, ic):
    n = control.value
    _grid = ic.Set("[N] -> { A[i,j] : 0 <= i < N and 0 <= j < N }").bind(N=n)
    _edges = ic.Relation("{ A[i,j] -> A[i+1,j]; A[i,j] -> A[i,j+1] }")
    _problem = ic.Problem(_grid, _edges)
    waves = _problem.wavefronts()
    assert waves.guarantees(_edges.restrict(_grid, _grid))
    _arrivals = {tuple(p): t for t, step in enumerate(waves.steps) for _, p in step}
    assert _arrivals == {(i, j): i + j for i in range(n) for j in range(n)}
    return n, waves


@app.cell
def _(mo, n, waves):
    _widths = " → ".join(str(len(step)) for step in waves.steps)
    mo.md(f"""
    A *wavefront* contains all cells ready at the start of one tick.
    `problem.wavefronts()` takes the ready cells together and then releases
    their successors. Every arrow increases `i+j` by one, so each wave
    follows a diagonal.

    **{n * n} cells in {len(waves.steps)} ticks.** The number of active workers
    grows and shrinks like this.

    **{_widths}**

    Trace a path along the top row and down the last column. Even with unlimited
    workers, those `2*n - 1` cells must run one after another.
    """)


@app.cell
def _(waves):
    waves.plot().interactive()


@app.cell
def _(mo):
    mo.md(r"""
    ## Separate work from elapsed time

    The **work** is the number of cell updates. The **critical path**
    is a longest chain of dependent updates. A worker cannot shorten a
    dependency chain by sharing it with another worker. A square of side
    four has 16 updates but only seven updates on that path. The wave
    schedule attains seven ticks if it has enough workers. Fewer workers
    may have to split one wide diagonal over multiple ticks.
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
def _(answer, expected, page):
    page.feedback(
        answer.value,
        expected,
        "The longest diagonal has one cell per row. Each needs a worker for that tick.",
        "Count the cells in a single wave when i+j equals n−1.",
    )


if __name__ == "__main__":
    app.run()
