import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import icosa as ic
    import marimo as mo
    import diagrams
    from classroom import Lesson

    page = Lesson(42)
    return diagrams, ic, mo, page


@app.cell
def _(page):
    page.intro(r"""
    Can one description stand for every triangular loop, including the empty one?
    Start with a question about a candidate visit (i,j). Does it occur for this
    input size N?

    ## Build a predicate

    A **predicate** is a question with a true or false answer. For this loop we
    need three comparisons. Test that i is nonnegative, that j is at least i, and
    that j is below N. Keep a point precisely when all three tests succeed.

    $$0 \le i \quad\land\quad i \le j \quad\land\quad j < N.$$

    Read $\land$ as “and”. For N = 4 the point (1,3) passes every
    comparison. The point (3,1) fails only the middle one. A formula
    describes even the points we have not tried.

    In **Presburger arithmetic** the variables range over integers. Start with
    constants, variables, addition, comparison and equality. Combine tests with
    and, or and negation. We can also ask whether there exists a value, or whether
    every value passes. A formula with free variables describes all assignments
    making it true.

    N is a **parameter** shared by every visit in one run. The two **dimensions**
    i and j vary within that run. Lower N to zero. Which comparison removes the
    origin?
    """)


@app.cell
def _(mo):
    control = mo.ui.slider(0, 6, step=1, value=4, show_value=True, label="Size N")
    mo.as_html(control)
    return (control,)


@app.cell
def _(control, ic, mo):
    n = control.value
    family = ic.Set("[N] -> { A[i,j] : 0<=i<=j<N }")
    visits = family.bind(N=n)
    points = {tuple(p) for _, p in visits.points()}
    assert points == {(i, j) for i in range(n) for j in range(i, n)}
    mo.show_code()
    return n, points


@app.cell
def _(diagrams, mo, n, points):
    mo.vstack(
        [
            diagrams.lattice(
                "Legal visits in a fixed six by six window", range(6), range(6), points
            ),
            mo.md(f"At N = {n}, **{len(points)}** assignments pass all three tests."),
        ]
    )


@app.cell
def _(mo):
    mo.md(r"""
    ## Find the boundary of the language

    An **affine** term adds a constant to a sum of variables with fixed
    coefficients. For instance, $3i - 2j + N + 1$ has coefficients 3, −2
    and 1 and a constant offset of 1. A comparison of two affine terms
    places a straight boundary in the space of their variables.

    The term 3i abbreviates i + i + i. The term Ni would need a different number
    of additions for every N. Unrestricted multiplication of two variables is
    outside this language, even if one of them is a parameter. Multiplication by a
    known constant is fine. So is division by a fixed positive integer, as we will
    derive.

    A fixed list of allowed sizes can sometimes rescue a model. If N can only be 2
    or 3, replace j = Ni by two cases, each with a constant multiplier. Sampling
    two sizes would give no such justification for an unbounded N.

    Over integers, j < N means j ≤ N − 1. Over rationals, N − 1/2 is a
    counterexample. Always name the universe before simplifying a formula.
    """)


@app.cell
def _(page):
    page.read(r"""
    Next, [hide a witness](43_projection.py) or [rule out every
    counterexample](44_universal.py).
    """)


@app.cell
def _(mo):
    answer = mo.ui.radio(
        ["i times N", "i squared", "3i + N"],
        label="Which term stays affine for unbounded i and N?",
    )
    expected = "3i + N"
    mo.as_html(answer)
    return answer, expected


@app.cell
def _(answer, expected, page):
    page.feedback(
        answer.value,
        expected,
        "Each variable has a constant coefficient.",
        "Expand multiplication as repeated addition.",
    )


if __name__ == "__main__":
    app.run()
