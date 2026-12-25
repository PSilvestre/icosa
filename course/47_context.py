import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import icosa as ic
    import marimo as mo
    import diagrams
    from classroom import Lesson

    page = Lesson(47)
    return diagrams, ic, mo, page


@app.cell
def _(page):
    page.intro(r"""
    A caller only passes indices from 0 to 4. Inside the callee a test accepts
    indices from 0 through 3. Can the generated code safely replace the test by i
    < 4?

    ## State the promise before dropping a bound

    A **context** is the set of inputs on which the result must be right. We are
    allowed to replace a set A by B inside context C exactly when their
    intersections with C are equal.

    Compare the two predicates on a larger window. Widen the caller's promise to
    admit a negative index. Look for an input where the shorter test admits an
    extra point.
    """)


@app.cell
def _(mo):
    control = mo.ui.checkbox(value=False, label="Also allow −1")
    mo.as_html(control)
    return (control,)


@app.cell
def _(control, ic, mo):
    lo = -1 if control.value else 0
    context = ic.Set(f"{{ X[i]:{lo}<=i<=4 }}")
    original = ic.Set("{ X[i]:0<=i<4 }")
    shortcut = ic.Set("{ X[i]:i<4 }")
    simpler = original.gist(context)
    assert (simpler & context) == (original & context)
    extra = (shortcut - original) & context
    assert extra.is_empty() == (lo == 0)
    mo.show_code()
    return context, extra, original, shortcut


@app.cell
def _(context, diagrams, extra, original, shortcut):
    _sets = [context, original & context, shortcut & context]
    _rows = []
    for _name, _s in zip(["Caller", "Original", "Shorter"], _sets):
        _points = {i for _, [i] in _s.points()}
        _rows.append((_name, ["●" if i in _points else None for i in range(-1, 5)]))
    diagrams.trace(
        "Behaviour within the caller's promise",
        range(-1, 5),
        _rows,
        errors={(2, i + 1) for _, [i] in extra.points()},
    )


@app.cell
def _(mo):
    mo.md(r"""
    ## Which equality did we prove?

    The original predicate always implies the shorter one. We therefore only need
    to search for extra points. With a caller that permits −1 we have such a
    point. If neither implication is known, check both differences.

    `simplify()` preserves a set everywhere. `gist(context)` may use the promise
    and guarantees equality inside it. The particular shorter formula is an
    optimization choice. We verify the contract independently of which formula the
    simplifier chooses.

    The same distinction applies to parameters. A generated loop specialized to N
    ≥ 1 needs a guard or a caller that establishes it. Binding N to 4 tests a
    single size and cannot establish the promise for all calls.
    """)


@app.cell
def _(page):
    page.read(r"""
    Compare a context with [a universal check](44_universal.py) and [a bounded
    memory guarantee](33_budget.py).
    """)


@app.cell
def _(mo):
    answer = mo.ui.radio(
        ["Anywhere", "Where C has been established"],
        label="If the original and shorter tests agree only inside C, where may we use the shorter test?",
    )
    expected = "Where C has been established"
    mo.as_html(answer)
    return answer, expected


@app.cell
def _(answer, expected, page):
    page.feedback(
        answer.value,
        expected,
        "Outside the context the proof makes no claim.",
        "Try calling the short version with −1.",
    )


if __name__ == "__main__":
    app.run()
