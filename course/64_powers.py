import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import figures as f
    import icosa as ic
    import marimo as mo
    from classroom import Lesson

    page = Lesson(64)
    return f, ic, mo, page


@app.cell
def _(page):
    page.intro(r"""
    Two buffers alternate roles. At each step the result moves from A to B or from
    B to A. If the result starts in A, can it reach B? Can it reach B in exactly
    eight steps?

    ## Keep the step count

    A **path** of length k follows k consecutive arrows. Composing a relation with
    itself twice gives the pairs joined by three arrows. The **transitive
    closure** collects the endpoints for every positive length. It forgets how
    many steps each pair needed.

    Icosa can also keep k as an input coordinate. The output is a wrapped pair
    holding both endpoints. Select one length, then unwrap to recover the relation
    for that length. Follow each starting buffer to the highlighted column.
    """)


@app.cell
def _(mo):
    control = mo.ui.slider(
        1, 8, step=1, value=4, show_value=True, label="Number of steps"
    )
    mo.as_html(control)
    return (control,)


@app.cell
def _(control, ic, mo):
    k = control.value
    step = ic.Relation("{A[]->B[]; B[]->A[]}")
    paths = step.powers()
    assert paths.is_exact
    pairs = paths.relation.image(ic.Set(f"{{[{k}]}}")).unwrap()
    assert pairs == step.power(k)
    closure = step.closure()
    assert closure.is_exact and paths.relation.range().unwrap() == closure.relation
    assert pairs == (step if k % 2 else step.domain().identity())
    mo.show_code()
    return k, step, pairs


@app.cell
def _(f, k, pairs, step):
    _swap = {a: b for (a, _), (b, _) in step.pairs()}
    _walk = {a: [a] for a in _swap}
    for _t in range(8):
        for _row in _walk.values():
            _row.append(_swap[_row[-1]])
    assert all(_walk[a][k] == b for (a, _), (b, _) in pairs.pairs())
    _rows = "".join(
        f.row(
            f.th(a)
            + "".join(f.td(value, f.state(t, k)) for t, value in enumerate(_walk[a]))
        )
        for a in "AB"
    )
    f.study(
        "Where does each starting buffer lead?",
        f.table("Buffer after each swap", ["Start", *range(9)], _rows, "pipeline"),
        f"Step {k} of 8. From A we reach {_walk['A'][k]}. From B we reach {_walk['B'][k]}. "
        + (
            "The next column shows one more swap."
            if k < 8
            else "Both buffers are back at the start."
        ),
    )


@app.cell
def _(mo):
    mo.md(r"""
    ## A return needs an even number of swaps

    Two steps restore both buffers to their original roles. Remove pairs of steps
    until zero or one remains. This proves the parity rule for arbitrarily large
    k. A closure alone would show all four pairs, including A to A via two steps.

    The flag `is_exact` matters. If the symbolic search runs out of its frontier
    budget, the relation may be a **cover**. A missing pair still rules out a
    path, while a present pair may be spurious. For a specific length we can check
    the corresponding power directly. A zero frontier budget differs from a
    request limit that stops the computation with an exception.
    """)


@app.cell
def _(page):
    page.read(r"""
    Review [wrapped pairs](41_products.py) or see how [cycles affect
    scheduling](22_conflicts.py).
    """)


@app.cell
def _(mo):
    answer = mo.ui.radio(
        ["Yes", "No"],
        label="A reaches A in two steps. Is A reachable from A in five steps?",
    )
    expected = "No"
    mo.as_html(answer)
    return answer, expected


@app.cell
def _(answer, expected, page):
    page.feedback(
        answer.value,
        expected,
        "Two pairs of swaps cancel, leaving one swap.",
        "Remove two arrows at a time.",
    )


if __name__ == "__main__":
    app.run()
