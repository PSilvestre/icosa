import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import figures as f
    import icosa as ic
    import marimo as mo
    from classroom import Lesson

    page = Lesson(69)
    return f, ic, mo, page


@app.cell
def _(page):
    page.intro(r"""
    A filter has a base cost of one unit per position. A second pass runs only on
    positions 2 through 5. On that interval its cost is $(\lfloor
    i/2\rfloor-1/2)^2$. What total should you report at position zero?

    ## Separate a value from the conditions for using it

    A **guarded value** has a formula and a domain. Outside the domain an
    evaluation returns `None`. Adding two formulas needs a value from both
    operands. The sum is defined on their intersection.

    If the second pass is deliberately skipped elsewhere, we know its charge there
    is zero. Extend it explicitly. Predict which entries will change and which
    will stay fractional.
    """)


@app.cell
def _(mo):
    control = mo.ui.checkbox(value=False, label="Charge zero outside the second pass")
    mo.as_html(control)
    return (control,)


@app.cell
def _(control, ic, mo):
    Q = ic.QuasiPolynomial
    row = ic.Set("{P[i]:0<=i<8}")
    active = ic.Set("{P[i]:2<=i<=5}")
    base = Q.constant(row, 1)
    block = Q.floor(active, axes={0: 1}, divisor=2)
    extra = (block - Q.constant(active, 1, 2)) ** 2
    cost = extra.extend_zero(row) if control.value else extra
    total = base + cost
    assert total.domain == (row if control.value else active)
    assert total.evaluate([0]) == (1 if control.value else None)
    assert 4 * total.evaluate([4]) == 13
    mo.show_code()
    return base, cost, total


@app.cell
def _(base, cost, f, total):
    _rows = []
    for _i in range(8):
        _cells = f.th(_i)
        for _charge in (base, cost, total):
            _value = _charge.evaluate([_i])
            if _value is None:
                _cells += f.td("", "off")
            elif _value == 0:
                _cells += f.td("0", "done focus")
            else:
                _cells += f.td(_value, "now" if _charge is total else "")
        _rows.append(f.row(_cells))
    f.study(
        "Which positions have a total charge?",
        f.table(
            "Exact charges by position", ["i", "Base", "Extra", "Total"], "".join(_rows)
        )
        + f.key(("Blank · undefined", "off"), ("0 · explicitly free", "done focus")),
        "A blank contribution leaves the total undefined. An explicit zero keeps the base cost.",
    )


@app.cell
def _(mo):
    mo.md(r"""
    ## Derive the fraction at position four

    At i = 4 the block number is 2. Subtracting a half gives 3/2. Squaring gives
    9/4 and adding one gives 13/4. The Python binding returns an exact rational,
    so we can test the result by multiplying by four.

    A restricted formula can mean either “this work does not run” or “the cost is
    unknown here”. Zero extension is justified in the first case. In the second it
    could turn an unmeasured implementation into the apparent winner.

    To join two separately priced regions, use `union` on disjoint domains. For
    overlapping regions an explicit rule must decide how to combine their values.
    """)


@app.cell
def _(page):
    page.read(r"""
    Compare [piecewise function graphs](50_pieces.py) and [a pointwise choice of
    implementations](70_folds.py).
    """)


@app.cell
def _(mo):
    answer = mo.ui.radio(
        ["0", "1", "None"],
        label="A cost is unknown at i = 6. What should the sum return there?",
    )
    expected = "None"
    mo.as_html(answer)
    return answer, expected


@app.cell
def _(answer, expected, page):
    page.feedback(
        answer.value,
        expected,
        "An unknown contribution leaves the total unknown.",
        "Do we know that the pass was skipped?",
    )


if __name__ == "__main__":
    app.run()
