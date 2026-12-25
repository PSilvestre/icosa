import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import icosa as ic
    import marimo as mo
    from classroom import Lesson

    page = Lesson(1)
    return ic, mo, page


@app.cell
def _(page):
    page.intro(
        """
    Imagine brightening a photo one pixel at a time. Loop over three rows,
    then over every column in each row. Call one visit `A[i,j]`, with row
    `i` and column `j`. How many visits does one extra column add?
    """,
    )


@app.cell
def _(mo):
    mo.md(r"""
    ## From loop counters to points

    A **statement** is the instruction in the loop body. An **instance** is one
    execution of it. A compiler needs a way to distinguish the visit that
    brightens the first pixel from the one that brightens the last. Give each
    visit the name A and record the two loop counters as its address.

    At four columns, row 1 contains `A[1,0]` through `A[1,3]`. There is no
    `A[1,4]`. Predict which new addresses appear
    when the width grows to five. In the photo below the last column is green.
    """)


@app.cell
def _(mo):
    control = mo.ui.slider(2, 8, step=1, value=4, show_value=True, label="Columns")
    mo.as_html(control)
    return (control,)


@app.cell
def _(columns):
    from diagrams import trace as _trace

    _trace(
        "Pixel positions in the photo",
        range(columns),
        [(f"Row {i}", [f"{i},{j}" for j in range(columns)]) for i in range(3)],
        focus={(i, columns - 1) for i in range(3)},
    )


@app.cell
def _(mo):
    mo.md("""
    ```python
    for i in range(3):
        for j in range(columns):
            brighten(i, j)
    ```

    The **iteration domain** is the set of all visits. A polyhedral
    compiler models visits as integer points inside shapes. Here the loop
    bounds draw a rectangle. Each row index `i` satisfies `0 <= i < 3`,
    so it can be 0, 1 or 2.

    We import Icosa as `ic`. In `ic.Set`, write the name and indices
    of the visit inside braces, then put the bounds after `:`.
    """)


@app.cell
def _(control, ic, mo):
    columns = control.value
    visits = ic.Set(f"{{ A[i,j] : 0 <= i < 3 and 0 <= j < {columns} }}")
    total = visits.count()
    mo.show_code()
    return columns, total, visits


@app.cell
def _(columns, mo, total, visits):
    assert sorted(visits.points()) == [
        ("A", [i, j]) for i in range(3) for j in range(columns)
    ]
    assert total == 3 * columns
    mo.md(f"""
    Python inserts `{columns}` into the string and turns each doubled brace
    into a single brace. Each dot stands for one execution of the loop body.
    The plot uses coordinate order. Read `i` horizontally and `j` vertically,
    even though a photo viewer normally draws rows from top to bottom.

    **3 × {columns} = {total} visits.** Each new column adds three dots.
    The set tells us which visits occur. We can still choose their order.
    """)


@app.cell
def _(visits):
    visits.plot().interactive()


@app.cell
def _(mo):
    mo.md(r"""
    ## What can the compiler change?

    Since i is an integer, i < 3 means i ≤ 2. Draw the lines i = 0 and
    i = 2 and keep the strip between them, including its edges. Do the
    same for j. The strips overlap in a rectangle.

    Each straight boundary keeps all points on one side, including the
    boundary itself. Such a region is a **half-space**. Intersect finitely
    many half-spaces to obtain a **polyhedron**. It can extend forever.
    Removing the upper bound on j would give an unbounded strip.

    The rectangle contains (1, 1.5), but the loop never visits it. The
    **integer lattice** is the grid of points with integer coordinates.
    Our domain consists of the lattice points inside or on the rectangle.

    The same rectangle works for a row scan and a column scan. If every visit changes
    only its own pixel, either order gives the same photo. A filter that reads
    its neighbours will need more information before we can say that.
    """)


@app.cell
def _(page):
    page.read(r"""
    When two loops visit the same points, how can we distinguish their orders?
    Try [reversing a copy loop](37_meaning.py), then give each visit
    a [timestamp](08_schedules.py).
    """)


@app.cell
def _(columns, mo):
    expected = f"A[2,{columns - 1}]"
    answer = mo.ui.radio(
        [f"A[3,{columns}]", expected, f"A[2,{columns}]"],
        label="Which visit has both the largest row and the largest column?",
    )
    mo.as_html(answer)
    return answer, expected


@app.cell
def _(answer, columns, expected, page):
    page.feedback(
        answer.value,
        expected,
        f"The last row is 2. Column {columns - 1} is the last one below {columns}.",
        "Start counting at zero and stop just before each upper bound.",
    )


if __name__ == "__main__":
    app.run()
