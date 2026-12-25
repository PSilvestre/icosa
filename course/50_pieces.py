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

    page = Lesson(50)
    return diagrams, f, ic, mo, page


@app.cell
def _(page):
    page.intro(r"""
    A blur needs one pixel beyond each end of a row. Its boundary policy clamps a
    negative coordinate to zero and a large coordinate to the last pixel. What
    happens when two pieces apply to the same input?

    ## Build a function from regions

    For a four-pixel row define three rules. Positions below 0 return 0. Positions
    0 through 3 return the position itself. Positions above 3 return 3. Each
    region has an affine expression and an explicit **guard**, the condition under
    which that expression applies.

    Let k be the last input covered by the left rule. Widen its guard to
    include 0 and then 1. Predict when the graph will first have two heights
    above one input.
    """)


@app.cell
def _(mo):
    control = mo.ui.slider(
        -1,
        1,
        step=1,
        value=0,
        show_value=True,
        label="Last input covered by the left rule",
    )
    mo.as_html(control)
    return (control,)


@app.cell
def _(control, ic, mo):
    k = control.value
    left = ic.Relation(f"{{ P[i]->X[0] : -2<=i<={k} }}")
    inside = ic.Relation("{ P[i]->X[i] : 0<=i<4 }")
    right = ic.Relation("{ P[i]->X[3] : 4<=i<=5 }")
    graph = left | inside | right
    first = graph.lex_min()
    last = graph.lex_max()
    conflict = (last - first).domain()
    assert graph.domain() == ic.Set("{P[i]:-2<=i<=5}")
    assert graph.is_single_valued() == (k <= 0)
    mo.show_code()
    return conflict, graph, inside, k


@app.cell
def _(conflict, diagrams, graph, mo):
    _points = {(i, x) for (_, [i]), (_, [x]) in graph.pairs()}
    _bad = {i for _, [i] in conflict.points()}
    mo.vstack(
        [
            diagrams.lattice(
                "Heights are addresses after clamping",
                range(-2, 6),
                range(4),
                _points,
                axes=("i", "x"),
                removed={(i, x) for i, x in _points if i in _bad},
            ),
            mo.md(
                f"**{len(_bad)}** inputs have conflicting answers. Crosses mark both answers at such an input."
            ),
        ]
    )


@app.cell
def _(f, ic, inside, k):
    _rows = []
    for _bound in (0, 1):
        _left = ic.Relation(f"{{P[i]->X[0]:-2<=i<={_bound}}}")
        _point = ic.Set(f"{{P[{_bound}]}}")
        _a = _left.image(_point)
        _b = inside.image(_point)
        _answers = _a | _b
        _rows.append(
            f.row(
                f.th(f"k = {_bound}")
                + f.td(_a.points()[0][1][0])
                + f.td(_b.points()[0][1][0])
                + f.td(
                    "Agreement" if _a == _b else "Conflict",
                    "done" if _a == _b else "bad",
                )
            )
        )
        assert _answers.count() == _bound + 1
    f.study(
        "What happens at the last input i = k of the left rule?",
        f.table(
            "Overlap at the boundary",
            ["Input", "Left", "Identity", "Result"],
            "".join(_rows),
        ),
        f"The graph uses k = {f.minus(k)}. At k = −1 the guards do not overlap.",
    )


@app.cell
def _(mo):
    mo.md(r"""
    ## Agreement matters more than overlap

    At 0 both applicable formulas return 0. A union keeps that pair once. At 1 the
    widened rule returns 0 while the identity returns 1. The union is now a valid
    relation but fails to define a function.

    This gives a conversion test for a finite graph. Compare the minimum and
    maximum on each nonempty fiber. If they agree there is just one possible
    value. Check coverage separately, since a missing input has neither extreme.
    Choosing the minimum unconditionally would silently introduce a tie-breaking
    policy.

    A **piecewise quasi-affine function** allows a quasi-affine formula on each of
    finitely many Presburger regions. The pieces can have holes and periodic
    guards. A compiler often splits overlapping guards into disjoint regions to
    produce unambiguous branches.

    ## Combining two results at one input

    Suppose the clamped address is f(i) and the position within a two-pixel
    block is g(i) = i mod 2. At i = 5 they give 3 and 1. Their **sum** is 4.
    Their **range product** keeps both results in the pair (3,1).
    Multiplying the values would give 3 and lose the lane.

    To construct either the sum or the pair, intersect each guard of f with
    each guard of g. Discard empty intersections and combine the formulas
    on each remaining region. Both functions must be defined there. A union
    instead admits inputs covered by either function and keeps every answer.
    """)


@app.cell
def _(page):
    page.read(r"""
    Use [extreme points](46_extrema.py) to check agreement, then [compose two
    functions](51_pullback.py).
    """)


@app.cell
def _(mo):
    answer = mo.ui.radio(
        ["Yes", "No"],
        label="Two pieces overlap at i = 0 and both return 0. Is the value ambiguous?",
    )
    expected = "No"
    mo.as_html(answer)
    return answer, expected


@app.cell
def _(answer, expected, page):
    page.feedback(
        answer.value,
        expected,
        "Both pieces contribute the same pair.",
        "Count distinct outputs.",
    )


if __name__ == "__main__":
    app.run()
