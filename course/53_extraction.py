import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import figures as f
    import icosa as ic
    import marimo as mo
    from classroom import Lesson

    page = Lesson(53)
    return f, ic, mo, page


@app.cell
def _(page):
    page.intro(r"""
    A triangular stencil reads two adjacent columns and writes their sum. Can we
    recover its entire access pattern without running the arithmetic?

    ```python
    for i in range(1, N):
        for j in range(i):
            if (i+j) % 2 == 0:
                Y[i,j] = X[i,j] + X[i,j+1]
    ```

    ## Keep the loop tests and the branch

    Name the assignment S. Its **instance domain** has one coordinate for each
    surrounding loop. The outer loop gives 1 ≤ i < N. The inner loop gives 0 ≤ j <
    i. Add the condition on i+j. This describes exactly when the body executes.
    The original loop visits those instances in increasing [i,j] order.

    Assume square arrays of side N and distinct storage. Follow a dot in the
    assignments grid to the two addresses it reads in the same row of X.
    Predict whether any read can run past the last column.
    """)


@app.cell
def _(mo):
    control = mo.ui.slider(2, 6, step=1, value=5, show_value=True, label="Side N")
    mo.as_html(control)
    return (control,)


@app.cell
def _(control, ic, mo):
    n = control.value
    test = ic.Set(f"{{S[i,j]:1<=i<{n} and 0<=j<i}}")
    body = test & ic.Set("{S[i,j]:(i+j)%2=0}")
    reads = ic.Relation("{S[i,j]->X[i,j]; S[i,j]->X[i,j+1]}").restrict(body)
    writes = ic.Relation("{S[i,j]->Y[i,j]}").restrict(body)
    allocated = ic.Set(f"{{X[i,j]:0<=i<{n} and 0<=j<{n}}}")
    assert reads.range() <= allocated
    assert body.count() == sum((i + j) % 2 == 0 for i in range(1, n) for j in range(i))
    assert writes.range().count() == body.count()
    mo.show_code()
    return allocated, body, n, reads, test, writes


@app.cell
def _(allocated, body, f, n, reads, test, writes):
    _active = {tuple(p) for _, p in body.points()}
    _skip = {tuple(p) for _, p in (test - body).points()}
    _requested = {tuple(p) for _, p in reads.range().points()}
    _slots = {tuple(p) for _, p in allocated.points()}

    def _grid(title, points, skipped):
        rows = ""
        for i in range(n):
            cells = f.th(i)
            for j in range(n + 1):
                if (i, j) in points:
                    cells += f.td("●", "done")
                elif (i, j) in skipped:
                    cells += f.td("×", "bad")
                else:
                    cells += f.td("", "idle" if (i, j) in _slots else "off")
            rows += f.row(cells)
        return f.panel(title, f.table(title, ["i ↓", *range(n + 1)], rows, "photo"))

    f.study(
        "Do both reads fit in X?",
        f.pair(
            _grid("Assignments S[i,j]", _active, _skip),
            _grid("Addresses read in X[i,j]", _requested, set()),
        )
        + f.key(
            ("● Executed or read", "done"), ("× Skipped", "bad"), ("Outside X", "off")
        ),
        f"Column j increases to the right. X ends at column {n - 1}. "
        f"The striped column {n} is outside the allocation.",
        f"Assignments · {body.count()} &nbsp; Reads · {reads.wrap().count()} "
        f"&nbsp; Writes · {writes.range().count()}. Every read fits.",
    )


@app.cell
def _(mo):
    mo.md(r"""
    ## Extract addresses before computing values

    A statement can have more than one read. Keep both pairs. The largest second
    subscript is j + 1 ≤ i ≤ N − 1, so a square allocation suffices. If the branch
    depended on a pixel value, these loop bounds alone would describe only a
    **potential** write domain. Treating every possible store as certain could
    erase a real data dependence.

    A **static control region** has control that we can express from loop counters
    and fixed parameters in the chosen affine language. A source extractor must
    also account for calls, side effects, aliases and the source language’s
    arithmetic. Here we translated one loop by hand and assumed integer
    expressions do not overflow. An opaque call that changes N during the loop
    would invalidate the model.
    """)


@app.cell
def _(page):
    page.read(r"""
    Compare [runtime decisions](35_guards.py) with [two views of the same
    memory](54_aliases.py).
    """)


@app.cell
def _(mo):
    answer = mo.ui.radio(
        ["Definite stores", "Potential stores"],
        label="If the condition instead reads a mask array, what do the bounds alone describe?",
    )
    expected = "Potential stores"
    mo.as_html(answer)
    return answer, expected


@app.cell
def _(answer, expected, page):
    page.feedback(
        answer.value,
        expected,
        "The mask might reject any candidate even though its indices are in bounds.",
        "Imagine an all-zero mask.",
    )


if __name__ == "__main__":
    app.run()
