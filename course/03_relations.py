import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import figures as f
    import foundations
    import icosa as ic
    import marimo as mo
    from classroom import Lesson

    page = Lesson(3)
    return f, foundations, ic, mo, page


@app.cell
def _(page):
    page.intro(
        """
    Blur a line of six pixels by averaging neighbors. For `i` from 0 to 4,
    visit `A[i]` computes `(X[i] + X[i+1]) / 2`.
    If you repaint one input pixel, which averages change?
    """,
    )


@app.cell
def _(mo):
    mo.md(r"""
    ## One changed input, several affected outputs

    Imagine caching the results of five averages. Repainting pixel 2
    invalidates both averages that used it. To repair the cache we also
    need the unchanged partner of each pixel pair.

    ```python
    for i in range(5):
        A[i] = (X[i] + X[i + 1]) / 2
    ```

    Follow the boxed X to the averages that need updating. Then follow
    those averages back to every input they need, including the boxed X.
    Try an endpoint before moving back into the middle.
    """)


@app.cell
def _(mo):
    control = mo.ui.slider(
        0, 5, step=1, value=2, show_value=True, label="Repaint X at index"
    )
    mo.as_html(control)
    return (control,)


@app.cell
def _(control, f, foundations, inputs, readers, reads):
    _changed = control.value
    _selected = f"X[{_changed}]"
    _averages = ("A", sorted(i for _, [i] in readers.points()))
    _pixels = ("X", sorted(i for _, [i] in inputs.points()))
    _edges = {(i, j) for (_, [i]), (_, [j]) in reads.restrict(readers).pairs()}
    _inverse = {(j, i) for i, j in _edges if j == _changed}
    f.study(
        f"Which averages change when we repaint {_selected}?",
        f.pair(
            f.panel(
                "Preimage · changed pixel to readers",
                foundations.mapping(
                    "Affected averages",
                    ("X", [_changed]),
                    _averages,
                    _inverse,
                    selected=_selected,
                ),
            ),
            f.panel(
                "Image · readers to inputs",
                foundations.mapping(
                    "Inputs to fetch", _averages, _pixels, _edges, selected=_selected
                ),
            ),
        ),
        f"The box marks {_selected} in both directions. Each average needs two pixels.",
    )


@app.cell
def _(mo):
    mo.md("""
    A **relation** is a set of pairs. Draw each pair as an arrow from
    a visit to a pixel it reads. Here each visit has two arrows.
    Follow arrows backwards from the repainted pixel to find its readers
    (**preimage**). Follow them forwards from those readers to find every
    input needed to recompute the averages (**image**).
    """)


@app.cell
def _(control, ic, mo):
    reads = ic.Relation("{ A[i] -> X[j] : 0 <= i < 5 and i <= j <= i+1 }")
    changed = ic.Set(f"{{ X[{control.value}] }}")
    readers = reads.preimage(changed)
    inputs = reads.image(readers)
    mo.show_code()
    return inputs, readers, reads


@app.cell
def _(control, inputs, mo, readers):
    _affected = [i for i in range(5) if control.value in (i, i + 1)]
    _pixels = {j for i in _affected for j in (i, i + 1)}
    assert sorted(readers.points()) == [("A", [i]) for i in _affected]
    assert sorted(inputs.points()) == [("X", [j]) for j in sorted(_pixels)]
    _names = " and ".join(f"`A[{i}]`" for _, [i] in readers.points())
    mo.md(f"""
    Recompute **{_names}**. These visits read **{inputs.count()} distinct
    pixels**. Compare an end pixel with a middle pixel.
    """)


@app.cell
def _(f, readers, reads):
    f.inspect_plot(reads.plot(domain=readers))


@app.cell
def _(mo):
    mo.md(r"""
    ## Why following the arrows back and forth matters

    For pixel 2 the affected visits are 1 and 2. They read the pairs
    `{1, 2}` and `{2, 3}`. The two reads of pixel 2 refer to one location.
    The image counts it once. This distinction between memory operations
    and distinct locations will determine how much storage a tile needs.
    """)


@app.cell
def _(page):
    page.read(r"""
    Keep the two directions straight when [tracking a change across several
    stages](16_demand.py). A reader needs its inputs, while an edited input
    can invalidate several outputs.
    """)


@app.cell
def _(inputs, mo):
    expected = str(inputs.count())
    answer = mo.ui.radio(
        ["1", "2", "3", "4"],
        label="How many distinct input pixels do these visits need in total?",
    )
    mo.as_html(answer)
    return answer, expected


@app.cell
def _(answer, expected, page, inputs):
    _names = ", ".join(f"X[{j}]" for _, [j] in inputs.points())
    page.feedback(
        answer.value,
        expected,
        f"The image contains {_names}. Each pixel counts once, even when two visits read it.",
        "Follow both arrows from every affected visit. Count the different destinations.",
    )


if __name__ == "__main__":
    app.run()
