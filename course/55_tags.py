import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import icosa as ic
    import marimo as mo
    import diagrams
    from classroom import Lesson

    page = Lesson(55)
    return diagrams, ic, mo, page


@app.cell
def _(page):
    page.intro(r"""
    Consider one call that stores a value and then reads the same cell. Now
    exchange the two operations inside that call. The statement domain, its
    timestamp and the set of accessed locations stay unchanged. Does the read
    still see the stored value?

    ## Give each occurrence an identity

    An **access site** identifies an individual read or write inside an instance.
    A **tagged access** keeps this identity alongside the instance. Use two tags,
    Load and Store. Both belong to the same statement S.

    A **phase** gives the local order of those events within S. Use phase zero for
    the first event and one for the second. X contains an incoming value of 7.
    Store writes 9. Predict which value Load returns.
    """)


@app.cell
def _(mo):
    control = mo.ui.checkbox(value=False, label="Read before storing")
    mo.as_html(control)
    return (control,)


@app.cell
def _(control, ic, mo):
    k = int(control.value)
    access = ic.Accesses(
        reads=ic.Relation("{Load[]->X[0]}"),
        must_writes=ic.Relation("{Store[]->X[0]}"),
        sites=ic.Relation("{Load[]->S[];Store[]->S[]}"),
        phases=ic.Relation(f"{{Store[]->[{k}];Load[]->[{1 - k}]}}"),
        entry=ic.Set("{X[0]}"),
    )
    facts = access.analyze_order(ic.Set("{S[]}"), ic.Relation("{}"))
    incoming = not facts.live_in.is_empty()
    assert incoming == bool(k)
    assert facts.must.is_empty() == incoming
    assert facts.raw.is_empty()
    mo.show_code()
    return (incoming,)


@app.cell
def _(diagrams, incoming, mo):
    _events = ["Load", "Store"] if incoming else ["Store", "Load"]
    mo.vstack(
        [
            diagrams.trace(
                "Two sites inside S",
                ["Entry", "Phase 0", "Phase 1"],
                [
                    ("Event", [None, *_events]),
                    ("X after", [7, 7 if incoming else 9, 9]),
                    ("Read", [None, 7 if incoming else None, None if incoming else 9]),
                ],
                focus={(2, 1 if incoming else 2)},
            ),
            mo.md(
                f"Load reads **{7 if incoming else 9}**. Its source is **{'the caller' if incoming else 'Store'}**."
            ),
        ]
    )


@app.cell
def _(mo):
    mo.md(r"""
    ## Project back to the owner

    The statement-level flow relation is empty in both runs. If we turned the
    internal store-to-load order into a strict dependence from S to itself, we
    would invent a cycle. The phases already establish the local order. A
    scheduler moving S as a unit must preserve its body.

    Tags also distinguish two reads of the same array by one statement. Dropping
    the tags early may preserve which locations are touched yet lose which
    occurrence uses a particular version. One instance can require both an
    incoming value and a value produced inside it.

    The empty order passed to the analysis describes one instance with no other
    instances to compare. For several instances we would also need their original
    order.
    """)


@app.cell
def _(page):
    page.read(r"""
    Compare a [live-in value](58_boundary.py) with a read after [a destructive
    operation](57_kills.py).
    """)


@app.cell
def _(mo):
    answer = mo.ui.radio(
        ["Yes", "No"],
        label="Would a strict edge S → S correctly express the local order?",
    )
    expected = "No"
    mo.as_html(answer)
    return answer, expected


@app.cell
def _(answer, expected, page):
    page.feedback(
        answer.value,
        expected,
        "A strict order cannot put S before itself. The phase belongs to the access site.",
        "How many statement instances exist?",
    )


if __name__ == "__main__":
    app.run()
