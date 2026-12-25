import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import icosa as ic
    import marimo as mo
    import diagrams
    from classroom import Lesson

    page = Lesson(44)
    return diagrams, ic, mo, page


@app.cell
def _(page):
    page.intro(r"""
    A filter reads a window centred on pixel i. It may read every offset d from −r
    through r. The array has seven elements. How can we certify that **all** the
    reads are in bounds?

    ## Turn a proof into a search

    One bad offset is enough to reject a centre. Form every allowed pair (i,d),
    then remove pairs with a valid address. Project the remaining pairs onto i.
    Subtract these unsafe centres from the candidate centres.

    $$\forall d\; (P(i,d)\Rightarrow Q(i,d)) \iff \neg\exists d\; (P(i,d)\land\neg Q(i,d)).$$

    Here P means that the offset belongs to the window and Q says the address is
    valid. Read the left side as “for every d, if P holds then Q holds”.
    The right side says “there exists no d where P holds and Q fails”.
    This is why a single cross rules out the entire column.

    Try i = 1 with r = 2. Offset −2 is in the window, but its address −1 is
    outside the array. Compare with i = 2. Where does its leftmost read land?
    """)


@app.cell
def _(mo):
    control = mo.ui.slider(0, 3, step=1, value=2, show_value=True, label="Radius")
    mo.as_html(control)
    return (control,)


@app.cell
def _(control, ic, mo):
    r = control.value
    pairs = ic.Set(f"{{A[i,d]:0<=i<7 and {-r}<=d<={r}}}")
    valid = pairs & ic.Set("{A[i,d]:0<=i+d<7}")
    bad = pairs - valid
    unsafe = bad.project(1)
    safe = ic.Set("{A[i]:0<=i<7}") - unsafe
    assert safe == ic.Set(f"{{A[i]:{r}<=i<{7 - r}}}")
    mo.show_code()
    return bad, r, safe, unsafe, valid


@app.cell
def _(bad, diagrams, mo, r, safe, unsafe, valid):
    _ok = {tuple(x) for _, x in valid.points()}
    _bad = {tuple(x) for _, x in bad.points()}
    mo.vstack(
        [
            diagrams.lattice(
                "One failed offset rules out its entire column",
                range(7),
                range(-r, r + 1),
                _ok,
                removed=_bad,
                axes=("i", "d"),
            ),
            mo.md(
                f"**{safe.count()} safe centres** · {bad.count()} bad pairs, affecting {unsafe.count()} centres."
            ),
        ]
    )


@app.cell
def _(mo):
    mo.md(r"""
    ## Check the extremes independently

    The address i + d increases with d. Its minimum is i − r and its maximum is i
    + r. The two checks i − r ≥ 0 and i + r ≤ 6 give exactly the interval tested
    by the assertion.

    Projecting the **valid** pairs instead would give centres with at least one
    valid read. At radius two, even centre zero can read offset zero. It still
    cannot read offset −1.

    If a centre has no enabled reads, there is no counterexample. The universal
    claim holds there. This is called **vacuous truth**. A separate condition is
    needed if the algorithm must perform at least one read.
    """)


@app.cell
def _(page):
    page.read(r"""
    Use [existential projection](43_projection.py) to check a [shifted array
    access](05_accesses.py).
    """)


@app.cell
def _(mo):
    answer = mo.ui.radio(
        ["Every centre", "Only centre 3", "None"],
        label="Which centres pass at radius three?",
    )
    expected = "Only centre 3"
    mo.as_html(answer)
    return answer, expected


@app.cell
def _(answer, expected, page):
    page.feedback(
        answer.value,
        expected,
        "The seven-element window exactly fills the array at centre 3.",
        "Test both endpoints.",
    )


if __name__ == "__main__":
    app.run()
