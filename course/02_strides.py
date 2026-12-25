import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import figures as f
    import icosa as ic
    import marimo as mo
    from classroom import Lesson

    page = Lesson(2)
    return f, ic, mo, page


@app.cell
def _(page):
    page.intro(
        """
    Sample a photo with three rows and nine columns. In each row, start at
    column zero and advance by a fixed step called the **stride**.
    Skip the damaged pixel `A[1,4]`. Will that skip always save a visit?
    """,
    )


@app.cell
def _(mo):
    mo.md(r"""
    ## Two reasons for a missing dot

    A loop can skip a whole column by changing the increment, or one pixel
    by testing its coordinates. These two decisions happen in order.

    ```python
    for i in range(3):
        for j in range(0, 9, stride):
            if (i, j) != (1, 4):
                sample(i, j)
    ```

    With a step of two, the loop reaches column 4 and the condition removes
    one visit. With a step of three, the loop never reaches that column.
    A dot means the camera took a sample. A cross marks a rejected visit.
    """)


@app.cell
def _(mo):
    control = mo.ui.slider(
        1, 5, step=1, value=2, show_value=True, label="Column stride"
    )
    mo.as_html(control)
    return (control,)


@app.cell
def _(f, sampled, stride, visits):
    _seen = {tuple(p) for _, p in visits.points()}
    _cut = {tuple(p) for _, p in (sampled - visits).points()}

    def _cell(i, j):
        if (i, j) in _cut:
            return f.td("×", "bad focus")
        return f.td("●", "done") if (i, j) in _seen else f.td("", "off")

    _rows = "".join(
        f.row(f.th(i) + "".join(_cell(i, j) for j in range(9))) for i in range(3)
    )
    f.study(
        f"Which pixels survive a stride of {stride}?",
        f.table("Samples by row and column", ["i ↓", *range(9)], _rows, "photo")
        + f.key(
            ("● Sampled", "done"), ("× Rejected", "bad"), ("Skipped column", "off")
        ),
        f"The stride reaches {sampled.count()} pixels. "
        + (
            "The test rejects A[1,4]."
            if _cut
            else "Column 4 is skipped before the test."
        ),
    )


@app.cell
def _(mo):
    mo.md("""
    The operator `%` gives the remainder after division. A remainder of
    zero picks multiples of the stride. For example, `j % 3 = 0` keeps
    columns 0, 3 and 6. Set subtraction removes any selected point
    that also belongs to the set on the right.
    """)


@app.cell
def _(control, ic, mo):
    stride = control.value
    sampled = ic.Set(f"{{ A[i,j] : 0 <= i < 3 and 0 <= j < 9 and j % {stride} = 0 }}")
    visits = sampled - ic.Set("{ A[1,4] }")
    mo.show_code()
    return sampled, stride, visits


@app.cell
def _(mo, sampled, stride, visits):
    _columns = range(0, 9, stride)
    assert sampled.count() == 3 * len(_columns)
    assert sorted(visits.points()) == [
        ("A", [i, j]) for i in range(3) for j in _columns if (i, j) != (1, 4)
    ]
    mo.md(f"""
    **{visits.count()} visits remain.** The stride picks columns
    {", ".join(map(str, _columns))}. Switch between 2 and 3.
    Can you find a gap in just one row? A missing column has a different cause.
    """)


@app.cell
def _(f, visits):
    f.inspect_plot(visits.plot())


@app.cell
def _(mo):
    mo.md(r"""
    ## Can a nonempty interval contain no visits?

    The bounds `1 ≤ 3j ≤ 2` keep everything between one third and two
    thirds, including one half. Neither 0 nor 1 lies inside. A compiler that
    asks whether a loop runs must look for **integer** solutions. A drawing
    of the continuous region alone can mislead us.

    For the sample loop, `j % stride = 0` says that some integer counter
    `k` satisfies `j = stride * k`. Dropping that counter's integrality
    would fill in all the gaps.
    """)


@app.cell
def _(ic, mo, stride):
    _points = ic.Set(f"{{ J[j] : 1 <= {stride}*j <= 2 }}")
    _inside = {j for _, [j] in _points.points()}
    assert _inside == {j for j in range(3) if 1 <= stride * j <= 2}
    _marks = []
    for _j in range(3):
        _x = 30 + 175 * _j
        _fill = "#09766e" if _j in _inside else "white"
        _marks.append(
            f'<circle cx="{_x}" cy="24" r="6" fill="{_fill}" stroke="currentColor"/>'
            f'<text x="{_x}" y="53" text-anchor="middle" fill="currentColor">{_j}</text>'
        )
    mo.vstack(
        [
            mo.md(
                f"Try the same stride in `1 ≤ {stride}j ≤ 2`. The shaded interval "
                f"contains **{len(_inside)}** integer points."
            ),
            mo.Html(
                '<svg viewBox="0 0 410 62" style="max-width:520px;width:100%" '
                'role="img" aria-label="Integer points in the interval">'
                f'<rect x="{30 + 175 / stride}" y="9" width="{175 / stride}" height="30" '
                'fill="#09766e" opacity=".25"/>'
                '<path d="M10 24H400" stroke="currentColor"/>'
                + "".join(_marks)
                + "</svg>"
            ),
        ]
    )


@app.cell
def _(page):
    page.read(r"""
    The hole at a damaged pixel also matters when a compiler [generates a C
    loop](24_c.py). A count alone can miss the gap.
    """)


@app.cell
def _(mo, sampled, visits):
    expected = str(sampled.count() - visits.count())
    answer = mo.ui.radio(
        ["0", "1", "3"],
        label="At this stride, how many visits would repairing the pixel add?",
    )
    mo.as_html(answer)
    return answer, expected


@app.cell
def _(answer, expected, page, stride):
    page.feedback(
        answer.value,
        expected,
        f"4 divided by {stride} leaves remainder {4 % stride}. "
        "Only a zero remainder puts the damaged pixel in the sample.",
        "Check whether repeated steps from zero land exactly on column 4.",
    )


if __name__ == "__main__":
    app.run()
