import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import figures as f
    import icosa as ic
    import marimo as mo
    from classroom import Lesson

    page = Lesson(16)
    return f, ic, mo, page


@app.cell
def _(page):
    page.intro(
        """
    A preview requests just one pixel from a row of eight. Each pixel goes
    through two passes of the same blur, averaging a position and its two neighbors.
    Values outside the row are zero in each pass. How much work survives?
    """,
    )


@app.cell
def _(mo):
    mo.md(r"""
    ## Start from a result instead of an input

    A full blur runs the same short loop twice. A **demand analysis** asks
    which of these operations have to run for the outputs someone actually
    requested. The arithmetic is pure, so skipping an unused result does
    not remove an observable side effect.

    ```python
    for i in range(8):
        Mid[i] = blur(X, i)
    for i in range(8):
        Out[i] = blur(Mid, i)
    ```

    Choose output 3. It reads positions 2, 3 and 4 of Mid. Trace each
    of those reads one level deeper. Green marks the union of the inputs
    they require. Move towards zero to see the padding take effect.
    """)


@app.cell
def _(mo):
    control = mo.ui.slider(
        0, 7, step=1, value=3, show_value=True, label="Requested pixel"
    )
    mo.as_html(control)
    return (control,)


@app.cell
def _(needed):
    from diagrams import trace as _trace

    _kept = {(name, i) for name, [i] in needed.points.points()}
    _layers = ["Out", "Mid", "X"]
    _chosen = {
        (r, i) for r, name in enumerate(_layers) for i in range(8) if (name, i) in _kept
    }
    _counts = [sum(name == layer for name, _ in _kept) for layer in _layers]
    _trace(
        "Required positions · " + " → ".join(map(str, _counts)),
        range(8),
        [
            (name, ["●" if (r, i) in _chosen else None for i in range(8)])
            for r, name in enumerate(_layers)
        ],
        focus=_chosen,
    )


@app.cell
def _(ic, mo):
    domain = ic.Set("{ X[i]:0<=i<8; Mid[i]:0<=i<8; Out[i]:0<=i<8 }")
    _reads = ic.Relation("{ Out[i]->Mid[j]: i-1<=j<=i+1; Mid[i]->X[j]: i-1<=j<=i+1 }")
    graph = ic.Demand(domain, _reads)
    mo.md("""
    **Follow reads backwards.** A seed is an output we must keep. Follow
    `Out[i] → Mid[j] → X[k]` until no new points appear. Icosa clips both
    ends of every read to the declared domain, so padding needs no input pixel.

    ```python
    reads = ic.Relation(
        "{ Out[i]->Mid[j]: i-1<=j<=i+1; Mid[i]->X[j]: i-1<=j<=i+1 }"
    )
    graph = ic.Demand(domain, reads)
    needed = graph.solve(seed)
    ```
    """)
    return domain, graph


@app.cell
def _(control, domain, f, graph, ic):
    _i = control.value
    needed = graph.solve(ic.Set(f"{{ Out[{_i}] }}"))
    _radius = {"Out": 0, "Mid": 1, "X": 2}
    assert needed.is_exact
    assert {(name, j) for name, (j,) in needed.points.points()} == {
        (name, j) for name, r in _radius.items() for j in range(8) if abs(j - _i) <= r
    }
    f.inspect_plot(needed.plot(domain=domain))
    return (needed,)


@app.cell
def _(domain, mo, needed):
    mo.md(f"""
    We can skip **{(domain - needed.points).count()} of {domain.count()} sites**
    across input loads and blur operations. Move to the left edge and follow
    how each pass widens the required interval on just one side.
    """)


@app.cell
def _(mo):
    mo.md(r"""
    ## Why stop when no new points appear?

    If every operation already in the set has all its inputs in the set,
    the retained work is sufficient. Starting from the requested result
    and adding only its prerequisites also avoids extra work in this
    example. For output 3, nine input references in the middle pass
    reduce to five distinct input positions. The rest are repeated uses.
    """)


@app.cell
def _(page):
    page.read(r"""
    Work through a single [image and preimage](03_relations.py) first. Here we
    repeat the same operation until the required set stops growing.
    """)


@app.cell
def _(control, mo):
    expected = "Yes" if control.value <= 2 else "No"
    answer = mo.ui.radio(["Yes", "No"], label="Could changing X[0] affect this output?")
    mo.as_html(answer)
    return answer, expected


@app.cell
def _(answer, expected, page):
    page.feedback(
        answer.value,
        expected,
        "Two passes can carry a change up to two positions from X[0].",
        "Start at X[0]. Which intermediate pixels read it? Who reads those pixels?",
    )


if __name__ == "__main__":
    app.run()
