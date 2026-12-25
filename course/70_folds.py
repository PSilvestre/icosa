import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import figures as f
    import icosa as ic
    import marimo as mo
    from classroom import Lesson

    page = Lesson(70)
    return f, ic, mo, page


@app.cell
def _(page):
    page.intro(r"""
    A scalar kernel costs two ticks per element. A vector kernel costs four ticks
    to start and one tick per element. It needs at least four elements. Which
    should run at each input size?

    ## Take a minimum at each input

    A **fold** combines the values defined at one point. A minimum fold chooses
    the cheapest available candidate. The scalar plan costs 2N. The vector plan
    costs N + 4 where its guard holds. They tie at N = 4. Change the start-up cost
    and predict the first strict win.

    The table has one column per size. Ties highlight both plans. A blank
    means a candidate is unavailable.
    """)


@app.cell
def _(mo):
    control = mo.ui.slider(
        1, 7, step=1, value=4, show_value=True, label="Vector start-up ticks"
    )
    mo.as_html(control)
    return (control,)


@app.cell
def _(control, ic, mo):
    Q = ic.QuasiPolynomial
    sizes = ic.Set("{Size[n]:1<=n<=8}")
    wide = ic.Set("{Size[n]:4<=n<=8}")
    n = Q.floor(sizes, axes={0: 1})
    setup = control.value
    scalar = n + n
    vector = n + Q.constant(wide, setup)
    best = ic.QuasiFold.min([scalar, vector])
    costs = [best.evaluate([i]) for i in range(1, 9)]
    assert costs == [2 * i if i < 4 else min(2 * i, i + setup) for i in range(1, 9)]
    assert best.minimum() == min(costs)
    assert best.maximum() == max(costs)
    mo.show_code()
    return scalar, vector, best, costs


@app.cell
def _(best, costs, f, scalar, vector):
    _rows = []
    for _label, _plan in [("Scalar", scalar), ("Vector", vector)]:
        _cells = f.th(_label)
        for _i, _minimum in enumerate(costs, 1):
            _price = _plan.evaluate([_i])
            if _price is None:
                _cells += f.td("", "off")
            else:
                _cells += f.td(_price, "now" if _price == _minimum else "")
        _rows.append(f.row(_cells))
    _worst = best.maximum()
    _rows.append(
        f.row(
            f.th("Best")
            + "".join(f.td(cost, "focus" if cost == _worst else "") for cost in costs)
        )
    )
    f.study(
        "Which plans have the lowest cost at each size?",
        f.table("Ticks per call", ["N", *range(1, 9)], "".join(_rows), "pipeline")
        + f.key(
            ("Winner", "now"), ("Unavailable", "off"), ("Worst of the best", "focus")
        ),
        f"At N = 8 the best available plan takes {_worst} ticks. "
        "This is the worst cost with per-size dispatch.",
    )


@app.cell
def _(mo):
    mo.md(r"""
    ## Change the order of the questions

    At setup cost four the best cost at N = 8 is 12. The smallest cost anywhere in
    the table is 2. Calling `minimum()` collapses the entire size dimension.
    Evaluating `best` preserves it. Global extrema enumerate a bounded domain at
    fixed parameters, subject to a point limit.

    The maximum of the best row gives a worst case when dispatch may depend on
    size. Choosing one plan in advance is a different optimization. In this
    example only the scalar kernel handles every size, so that policy costs up to
    16 ticks.

    A fold gives a value. To recover all winning plans, compare each defined
    candidate with that value. A tie can leave several valid choices.
    """)


@app.cell
def _(page):
    page.read(r"""
    Use [guarded arithmetic](69_guarded.py) before comparing [multiple
    objectives](20_objectives.py).
    """)


@app.cell
def _(mo):
    answer = mo.ui.radio(
        ["Scalar only", "Vector only", "Both"],
        label="At setup four, which plan wins at N = 4?",
    )
    expected = "Both"
    mo.as_html(answer)
    return answer, expected


@app.cell
def _(answer, expected, page):
    page.feedback(
        answer.value,
        expected,
        "Both plans are available and cost eight ticks.",
        "Evaluate both formulas on the first vector size.",
    )


if __name__ == "__main__":
    app.run()
