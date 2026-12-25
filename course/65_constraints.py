import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import diagrams
    import figures as f
    import icosa as ic
    import marimo as mo
    from classroom import Lesson

    page = Lesson(65)
    return diagrams, f, ic, mo, page


@app.cell
def _(page):
    page.intro(r"""
    An address decoder puts pixel i in block j, with three pixels per block. How
    can we tell whether a proposed pair belongs to the relation without listing
    every pair?

    ## Read one row of coefficients

    For a fixed j the condition is $3j \le i \le 3j+2$. Subtract the left side
    from the right in each comparison. The two results, $i-3j$ and $2+3j-i$, must
    both be nonnegative. At i = 5 and j = 1 they are 2 and 0.

    A **basic piece** collects simultaneous tests. Each row has a test, an
    optional modulus and a linear form. The form holds a constant and triples
    giving a column kind, a position and a coefficient. Pick an input and test the
    three possible output blocks against Icosa’s exported rows.
    """)


@app.cell
def _(mo):
    control = mo.ui.slider(0, 8, step=1, value=5, show_value=True, label="Input pixel")
    mo.as_html(control)
    return (control,)


@app.cell
def _(control, ic, mo):
    i = control.value
    blocks = ic.Relation("{X[i]->B[j]:3j<=i<=3j+2}")
    ((_spaces, params, pieces),) = blocks.basic_pieces()
    ((locals_, guards),) = pieces
    assert not locals_ and not params
    assert all(test == "ge" for test, _, _ in guards)

    def slack(form, j):
        constant, terms = form
        values = {"input": [i], "output": [j]}
        return constant + sum(values[kind][col] * a for kind, col, a in terms)

    rows = [[slack(form, j) for j in range(3)] for _, _, form in guards]
    ok = [all(row[j] >= 0 for row in rows) for j in range(3)]
    actual = blocks.image(ic.Set(f"{{X[{i}]}}"))
    assert actual == ic.Set(f"{{B[{ok.index(True)}]}}")
    assert sum(ok) == 1
    mo.show_code()
    return i, rows, ok


@app.cell
def _(diagrams, i, ok, rows):
    diagrams.trace(
        f"Slack at pixel {i}. Negative entries reject the block.",
        [f"B[{j}]" for j in range(3)],
        [(f"Test {r + 1}", row) for r, row in enumerate(rows)],
        focus={(r, j) for r in range(len(rows)) for j in range(3) if ok[j]},
        errors={
            (r, j) for r, row in enumerate(rows) for j, s in enumerate(row) if s < 0
        },
    )


@app.cell
def _(mo):
    mo.md(r"""
    ## From one piece to a union

    Zero slack means a point lies on the boundary and passes the test. A single
    negative entry rejects that column. Which test appears first has no
    mathematical significance.

    This evaluator handles one flat piece of inequalities. For multiple pieces,
    accept a pair when **any** piece passes **all** its guards. Use the tuple
    signatures to distinguish input and output spaces. Parameter columns read
    values shared by a whole run.

    A floor may introduce a local variable. Evaluate its definition before
    dependent tests and retain the guards. A local without a definition is an
    existential witness. Substituting zero for it would change the question.
    """)


@app.cell
def _(f, ic):
    _a = ic.Set("{A[i]:false}")
    _b = ic.Set("{B[]}")
    assert _a.is_empty() and _b.count() == 1
    f.study(
        "Does a space with no coordinates have no visits?",
        f.table(
            "Visit counts by space",
            ["Space", "Coordinates", "Visits"],
            f.row(f.th("A[i]") + f.td("One") + f.td(_a.count(), "off"))
            + f.row(f.th("B[]") + f.td("None") + f.td(_b.count(), "now")),
        ),
        "A[i] has a test that is always false, so no i qualifies. "
        "B[] needs no coordinate and names one visit.",
    )


@app.cell
def _(page):
    page.read(r"""
    See [how division introduces a witness](45_division.py) or [hide one by
    projection](43_projection.py).
    """)


@app.cell
def _(mo):
    answer = mo.ui.radio(
        ["Yes", "No"], label="Does a zero slack fail a non-strict inequality?"
    )
    expected = "No"
    mo.as_html(answer)
    return answer, expected


@app.cell
def _(answer, expected, page):
    page.feedback(
        answer.value,
        expected,
        "Equality is allowed at either end of the block.",
        "Try i = 3j.",
    )


if __name__ == "__main__":
    app.run()
