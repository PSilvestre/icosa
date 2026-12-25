import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import icosa as ic
    import marimo as mo
    import diagrams
    from classroom import Lesson

    page = Lesson(67)
    return diagrams, ic, mo, page


@app.cell
def _(page):
    page.intro(r"""
    An allocation contains N bytes. A record occupies two bytes. You may store x
    complete records when 0 ≤ 2x ≤ N. At N = 5, where is the right boundary? How
    many records actually fit?

    ## Solve the continuous problem first

    A **rational relaxation** lets the coordinate take fractional values. A vertex
    is a corner of that region. In one dimension the corners are the two
    endpoints. The left one is zero and the right one solves 2x = N.

    Inspect the endpoint as an exact fraction and compare it with the largest
    integer visit. The arrow marks the boundary. Green dots mark the whole
    counts that fit.
    """)


@app.cell
def _(mo):
    control = mo.ui.slider(
        1, 7, step=1, value=5, show_value=True, label="Bytes available"
    )
    mo.as_html(control)
    return (control,)


@app.cell
def _(control, ic, mo):
    n = control.value
    fits = ic.Set("[N]->{A[x]:0<=2x<=N}")
    corners = [v.evaluate(N=n)[0] for v in fits.vertices()]
    right = max(corners)
    whole = sorted(x for _, [x] in fits.points({"N": n}))
    assert 2 * right == n
    assert whole == list(range(n // 2 + 1))
    tight = ic.Set("[N]->{A[x]:2x=N and N>=0}")
    assert tight.bind(N=n).is_empty() == (n % 2 == 1)
    mo.show_code()
    return right, whole


@app.cell
def _(diagrams, right, whole):
    diagrams.interval(
        f"Right vertex {right} · largest whole count {whole[-1]}",
        range(5),
        right,
        whole,
    )


@app.cell
def _(mo):
    mo.md(r"""
    ## Rounding depends on the question

    At five bytes, 5/2 lies on the boundary. Rounding down to 2 solves the
    capacity question because all smaller nonnegative counts are allowed. A
    requirement to fill the allocation **exactly** changes the inequality into an
    equality. Rounding the corner now breaks the constraint. No integer solution
    exists at five.

    Each symbolic vertex carries its own parameter domain. Evaluating outside that
    domain returns `None`. A defined vertex can still have a denominator greater
    than one. Icosa’s vertex query expects one flat affine conjunction per space.
    A union of disconnected pieces needs separate analysis.
    """)


@app.cell
def _(page):
    page.read(r"""
    Contrast [integer extrema](46_extrema.py) with [the domain of a guarded
    value](69_guarded.py).
    """)


@app.cell
def _(mo):
    answer = mo.ui.radio(
        ["Zero", "One", "Two"],
        label="For N = 3, how many integer solutions have 2x = N?",
    )
    expected = "Zero"
    mo.as_html(answer)
    return answer, expected


@app.cell
def _(answer, expected, page):
    page.feedback(
        answer.value,
        expected,
        "The relaxed solution 3/2 is fractional.",
        "An even left side cannot equal an odd right side.",
    )


if __name__ == "__main__":
    app.run()
