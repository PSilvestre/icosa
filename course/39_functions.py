import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import figures as f
    import foundations
    import icosa as ic
    import marimo as mo
    from classroom import Lesson

    page = Lesson(39)
    return f, foundations, ic, mo, page


@app.cell
def _(page):
    page.intro(r"""
    A device routes four inputs to three bins. Can we recover the input from the
    bin number? Can one input go to two bins? These questions look in opposite
    directions.

    ## Look at one source at a time

    A **binary relation** is a set of ordered pairs. Fix a source and collect all
    its destinations. That set is its **fiber**. A relation is **single-valued**
    when each fiber has at most one element. It is a total function on a chosen
    input set when every input also has at least one image.

    Route input i to bin i modulo three. Add a second arrow from input 1. Before
    you do, find two inputs with a shared destination. Compare with a second
    device that sends i to 3 − i and disconnects input 3. Which bin is empty?
    """)


@app.cell
def _(mo):
    control = mo.ui.checkbox(value=False, label="Also send input 1 to bin 2")
    mo.as_html(control)
    return (control,)


@app.cell
def _(control, ic, mo):
    route = ic.Relation("{ I[i]->B[i%3] : 0<=i<4 }")
    if control.value:
        route = route | ic.Relation("{ I[1]->B[2] }")
    single = route.is_single_valued()
    unique = route.is_injective()
    onto = route.range() == ic.Set("{ B[b]:0<=b<3 }")
    assert single != control.value
    assert unique == route.T.is_single_valued()
    assert not unique and onto
    mo.show_code()
    return route, single


@app.cell
def _(f, foundations, ic, route, single):
    _full = ic.Relation("{I[i]->B[3-i]:0<=i<4}")
    _short = _full.restrict(ic.Set("{I[i]:i<3}"))
    assert _short.is_injective() and _short.is_single_valued()
    assert _full.range() - _short.range() == ic.Set("{B[0]}")

    def _view(label, relation, bins):
        _edges = {(i, b) for (_, [i]), (_, [b]) in relation.pairs()}
        return foundations.mapping(label, ("I", range(4)), ("B", range(bins)), _edges)

    f.study(
        "Which bins have two incoming arrows? Which have none?",
        f.pair(
            f.panel(
                "Collision · input modulo three",
                _view("Two arrows into bin zero", route, 3),
                "Inputs 0 and 3 share B[0]. All three bins receive an arrow.",
            ),
            f.panel(
                "Missing route · remove input 3",
                _view("No arrow into bin zero", _short, 4),
                "Only I[3] could reach B[0]. Its removal leaves the bin empty.",
            ),
        ),
        f"Modulo routing is {'single-valued' if single else 'no longer single-valued'}, "
        "onto and non-injective. The restricted route stays single-valued and injective "
        "but loses coverage of the original target.",
    )


@app.cell
def _(mo):
    mo.md(r"""
    ## Now look backwards

    **Injective** means no destination has two different sources. Equivalently,
    the reversed relation is single-valued. Bin 0 receives both 0 and 3. Forward
    evaluation can therefore be deterministic even when inversion is ambiguous.

    A function is **surjective** onto a specified target if it reaches every
    member. With three bins the initial routing is onto. Declare a fourth bin and
    the same arrows leave a hole. A total, injective, surjective function is a
    **bijection**. Reversing its arrows gives a total inverse.

    An empty relation passes both uniqueness tests. It cannot implement a total
    function on four inputs. Check the domain separately.
    """)


@app.cell
def _(page):
    page.read(r"""
    Use both directions to [verify a thread launch](25_cuda.py) or [compose
    several maps](40_composition.py).
    """)


@app.cell
def _(mo):
    answer = mo.ui.radio(
        ["Injectivity", "Single-valuedness", "Totality"],
        label="What does a destination with two incoming arrows disprove?",
    )
    expected = "Injectivity"
    mo.as_html(answer)
    return answer, expected


@app.cell
def _(answer, expected, page):
    page.feedback(
        answer.value,
        expected,
        "Different inputs have the same image.",
        "Reverse both arrows.",
    )


if __name__ == "__main__":
    app.run()
