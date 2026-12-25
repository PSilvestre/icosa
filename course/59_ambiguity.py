import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import icosa as ic
    import marimo as mo
    import diagrams
    from classroom import Lesson

    page = Lesson(59)
    return diagrams, ic, mo, page


@app.cell
def _(page):
    page.intro(r"""
    Two workers A and B definitely write one cell. A barrier makes both finish
    before a reader R. Does the barrier determine which value R sees?

    ## Enumerate the legal serial orders

    A **strict partial order** excludes self-pairs and includes the consequence of
    every chain. The pairs A before R and B before R leave A and B incomparable. A
    **linear extension** orders everything while respecting those pairs.

    Our abstract model admits A,B,R and B,A,R. The last writer differs. Add A
    before B and predict which row of the table survives. This is reasoning about
    legal serializations. A language with undefined behaviour for unsynchronized
    writes needs separate synchronization before this model applies.
    """)


@app.cell
def _(mo):
    control = mo.ui.checkbox(value=False, label="Require A before B")
    mo.as_html(control)
    return (control,)


@app.cell
def _(control, ic, mo):
    ordered = control.value
    domain = ic.Set("{A[];B[];R[]}")
    order = ic.Relation("{A[]->R[];B[]->R[]}")
    if ordered:
        order = order | ic.Relation("{A[]->B[]}")
    a = ic.Accesses(
        must_writes=ic.Relation("{A[]->X[0];B[]->X[0]}"),
        reads=ic.Relation("{R[]->X[0]}"),
    )
    f = a.analyze_order(domain, order)
    writers = {p[0] for p, _ in f.raw.pairs()}
    assert f.ambiguous.is_empty() == ordered
    assert writers == ({"B"} if ordered else {"A", "B"})
    mo.show_code()
    return f, ordered, writers


@app.cell
def _(diagrams, f, mo, ordered, writers):
    _rows = [("First", ["A", "B", "R", "B"])]
    if not ordered:
        _rows.append(("Second", ["B", "A", "R", "A"]))
    mo.vstack(
        [
            diagrams.trace(
                "Each row respects every required pair",
                ["1", "2", "3", "R sees"],
                _rows,
                focus={(i, 3) for i in range(len(_rows))},
            ),
            mo.md(
                f"Possible sources **{', '.join(sorted(writers))}**. Conflicting ordered pairs reported as ambiguous **{len(f.ambiguous.pairs())}**."
            ),
        ]
    )


@app.cell
def _(mo):
    mo.md(r"""
    ## A successful run can hide the problem

    If a simulator always chooses A first, it always reports B as the source. That
    trace supplies one legal answer. It does not prove that the partial order
    forces it. Intersect the guarantees across all permitted executions before
    optimizing.

    With A before B, transitivity also requires A before R. The explicit order
    supplied to `analyze_order` includes this pair. Omitting it would describe an
    incomplete order even if the remaining arrows suffice for a human to infer it.

    Ambiguity about order calls for more information about synchronization.
    Uncertainty about whether a store executes calls for better control-flow
    information. Both can give the same possible writers.
    """)


@app.cell
def _(page):
    page.read(r"""
    Compare [optional stores](56_optional.py) and the [unordered branches of a
    schedule tree](12_trees.py).
    Consider [many readers of an entire row](71_dense.py).
    """)


@app.cell
def _(mo):
    answer = mo.ui.radio(
        ["Yes", "No"],
        label="Can a barrier after A and B alone decide their relative order?",
    )
    expected = "No"
    mo.as_html(answer)
    return answer, expected


@app.cell
def _(answer, expected, page):
    page.feedback(
        answer.value,
        expected,
        "Both orders reach the barrier before R.",
        "Exchange A and B without moving R.",
    )


if __name__ == "__main__":
    app.run()
