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

    page = Lesson(55)
    return diagrams, f, ic, mo, page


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
def _(f, ic):
    _owner = ic.Relation("{L[0]->S[]; L[1]->S[]}")
    _loads = ic.Relation("{L[i]->X[0]:0<=i<2}")
    _pairs = _owner.T.then(_loads)
    assert _pairs == ic.Relation("{S[]->X[0]}")
    _marks = f.text(65, 17, "In phase order", "bold")
    _marks += f.text(243, 17, "By owner", "bold")
    for (_, [_i]), (_, [_j]) in sorted(_loads.pairs()):
        _y = 44 + 48 * _i
        _marks += f.rect(6, _y - 16, 120, 32, "#d4ede3")
        _marks += f.text(66, _y + 5, f"L[{_i}] → X[{_j}]")
        _marks += f.arrow(130, _y, 180, 68)
    _marks += f.rect(184, 52, 118, 32, "#d4ede3", "#122f34")
    _marks += f.text(243, 73, "S[] → X[0]", "bold")
    f.study(
        "What survives when both reads belong to S?",
        f.svg(308, 115, "Two tagged reads merge into one statement access", _marks),
        "L[0] runs before L[1]. Both read X[0]. Projecting through the owner "
        "gives the same pair twice, and a relation keeps each pair once.",
        f"{_loads.wrap().count()} tagged uses → {_pairs.wrap().count()} S-to-X pair.",
    )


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
