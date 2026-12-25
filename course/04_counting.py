import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import icosa as ic
    import marimo as mo
    from classroom import Lesson

    page = Lesson(4)
    return ic, mo, page


@app.cell
def _(page):
    page.intro(
        """
    A gallery compares each photo with itself and all earlier photos.
    Visit `A[i,j]` compares photo `i` with photo `j`. Number both from zero.
    How quickly does the work grow as the gallery fills up?
    """,
    )


@app.cell
def _(mo):
    mo.md(r"""
    ## Count a row before counting the gallery

    With three photos, comparing every ordered pair would visit nine
    positions. Comparing photo 2 with photo 0 tells us as much as comparing
    0 with 2. Keep the copy below the diagonal and keep the diagonal itself.

    ```python
    for i in range(N):
        for j in range(i + 1):
            compare(i, j)
    ```

    Read each entry as the number of comparisons completed so far in this
    scan. The green row is exactly the work added by the newest photograph.
    """)


@app.cell
def _(mo):
    control = mo.ui.slider(2, 9, step=1, value=4, show_value=True, label="Photos (N)")
    mo.as_html(control)
    return (control,)


@app.cell
def _(n):
    from diagrams import trace as _trace

    _trace(
        "Comparison number in row order",
        range(n),
        [
            (
                f"Photo {i}",
                [i * (i + 1) // 2 + j + 1 if j <= i else None for j in range(n)],
            )
            for i in range(n)
        ],
        focus={(n - 1, j) for j in range(n)},
    )


@app.cell
def _(mo):
    mo.md("""
    The prefix `[N] ->` declares a **parameter**. One value of `N` applies
    to the whole gallery, while `i` and `j` vary between visits.
    The condition `j <= i` keeps each pair in just one order.
    `cardinality()` derives a symbolic count, a function we can evaluate
    for many gallery sizes.
    """)


@app.cell
def _(ic, mo):
    pairs = ic.Set("[N] -> { A[i,j] : 0 <= j <= i < N }")
    comparisons = pairs.cardinality()
    mo.show_code()
    return comparisons, pairs


@app.cell
def _(comparisons, control, mo, pairs):
    n = control.value
    total = comparisons(N=n)
    assert total == pairs.count(N=n) == sum(range(1, n + 1))
    _large = comparisons(N=1_000_000)
    assert _large == 1_000_000 * 1_000_001 // 2
    mo.md(f"""
    **{total} comparisons** for {n} photos. Read the triangle by fixing
    `i`. Row zero has one point and each new row adds one more than
    the previous row.

    Two copies of the triangle make a rectangle of size `N × (N + 1)`.
    So the count is `N × (N + 1) / 2`. Evaluating
    `comparisons(N=1_000_000)` gives **{_large:,}**
    without listing the pairs.
    """)
    return n, total


@app.cell
def _(n, pairs):
    pairs.plot({"N": n}).interactive()


@app.cell
def _(mo):
    mo.md(r"""
    ## Why keep N symbolic?

    For a fixed size, enumeration visits every pair. A symbolic count keeps
    the dependence on the input size in the result. For instance, doubling
    the gallery from four to eight increases the work from 10 to 36.
    A compiler can compare two strategies at many sizes using one formula.
    The diagonal contributes the extra linear term in the count.
    """)


@app.cell
def _(page):
    page.read(r"""
    Apply the same counting trick to [batches of photographs](21_frontier.py).
    The number of batches jumps when one more photograph needs a new batch.
    """)


@app.cell
def _(comparisons, mo, n, total):
    _next = comparisons(N=n + 1)
    assert _next == total + n + 1
    expected = str(_next)
    answer = mo.ui.radio(
        [str(total + n), expected, str(total + n + 2)],
        label=f"After adding one more photo, how many comparisons will {n + 1} photos need?",
    )
    mo.as_html(answer)
    return answer, expected


@app.cell
def _(answer, expected, page, n, total):
    page.feedback(
        answer.value,
        expected,
        f"Keep the original {total} and add {n + 1} comparisons in row {n}.",
        "Include the comparison of the new photo with itself.",
    )


if __name__ == "__main__":
    app.run()
