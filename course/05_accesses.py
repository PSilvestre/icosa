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

    page = Lesson(5)
    return figures, ic, mo, page, schedules


@app.cell
def _(page):
    page.intro(
        """
    Shift a line of six pixels. Each visit `A[i]` copies `X[i + d]` into
    `Y[i]`. Only indices 0 through 5 exist in each array.
    With a negative shift, which visits try to read before the first pixel?
    """,
    )


@app.cell
def _(mo):
    mo.md(r"""
    ## Translate the loop bounds into address bounds

    ```python
    for i in range(6):
        Y[i] = X[i + d]
    ```

    Here `X` is a mathematical array with addresses 0 through 5. The loop
    is pseudocode. Python lists count negative indices from the end, but
    this model has no rule that turns −1 into 5. Trace each visit to the
    address it requests.

    With a shift of one the last visit asks for `X[6]`. With a shift of
    minus one the first visit asks for `X[-1]`. Predict what happens at
    zero before trying another shift.
    """)


@app.cell
def _(mo):
    control = mo.ui.slider(-2, 2, step=1, value=1, show_value=True, label="Shift (d)")
    mo.as_html(control)
    return (control,)


@app.cell
def _(allocated, control, pattern, schedules, visits):
    _d = control.value
    _requests = {}
    for _shift in (_d, -_d if _d else -1):
        _pairs = pattern.bind(d=_shift).restrict(visits).pairs()
        _requests[_shift] = {i: j for (_, [i]), (_, [j]) in _pairs}
    schedules.bounds(_d, _requests, allocated)


@app.cell
def _(mo):
    mo.md("""
    An **access** connects a visit to a memory location. Here the visit
    indices and valid input indices have the same limits, but different
    names. Bind `d` to the chosen shift and find the image of the visits.
    Subtract the allocated locations to expose any invalid addresses.
    Take their preimage and use `&` (intersection) to keep only visits
    that actually run.
    """)


@app.cell
def _(control, ic, mo):
    visits = ic.Set("{ A[i] : 0 <= i < 6 }")
    allocated = ic.Set("{ X[j] : 0 <= j < 6 }")
    pattern = ic.Relation("[d] -> { A[i] -> X[i+d] }")
    reads = pattern.bind(d=control.value)
    outside = reads.image(visits) - allocated
    unsafe = reads.preimage(outside) & visits
    mo.show_code()
    return allocated, outside, pattern, reads, unsafe, visits


@app.cell
def _(control, mo, outside, unsafe):
    _d = control.value
    _bad = [i for i in range(6) if not 0 <= i + _d < 6]
    assert sorted(unsafe.points()) == [("A", [i]) for i in _bad]
    assert sorted(outside.points()) == [("X", [i + _d]) for i in _bad]
    _names = " and ".join(f"`X[{j}]`" for _, [j] in outside.points())
    _result = (
        f"The loop reaches {_names} outside the array." if _bad else "Every read fits."
    )
    mo.md(f"""
    **{_result}** The notebook’s full relation shows every requested address before
    any bounds check. Its axis extends to the last request, even if that
    request lies outside the allocation.
    """)


@app.cell
def _(figures, reads, visits):
    figures.inspect_plot(reads.plot(domain=visits))


@app.cell
def _(mo):
    mo.md(r"""
    ## Find a safe loop without testing every address

    A safe iteration must satisfy both `0 ≤ i < 6` and `0 ≤ i+d < 6`.
    Subtracting the shift in the second condition gives the interval
    `−d ≤ i < 6−d`. Intersecting the intervals gives a loop from
    `max(0, −d)` up to, but excluding, `min(6, 6−d)`. A compiler can
    use these bounds for an interior loop and treat the boundary separately.
    """)


@app.cell
def _(page):
    page.read(r"""
    An address can be inside the array and still be wrong. To find out which
    value it contains, follow the [history of writes](06_dependences.py).
    """)


@app.cell
def _(mo, unsafe):
    _start = "Trim the start"
    _end = "Trim the end"
    _keep = "Keep all visits"
    expected = _keep
    if unsafe:
        expected = _start if ("A", [0]) in unsafe.points() else _end
    answer = mo.ui.radio(
        [_start, _end, _keep],
        label="To skip only the invalid reads, how should we change the loop over i?",
    )
    mo.as_html(answer)
    return answer, expected


@app.cell
def _(answer, control, expected, page):
    page.feedback(
        answer.value,
        expected,
        f"The first visit requests index {control.value} and the last requests "
        f"{5 + control.value}. Keep exactly the visits where 0 ≤ i + d < 6.",
        "Follow A[0] and A[5] to their targets. Are both indices between 0 and 5?",
    )


if __name__ == "__main__":
    app.run()
