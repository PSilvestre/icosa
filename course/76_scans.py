import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import figures as f
    import icosa as ic
    import marimo as mo
    from classroom import Lesson

    page = Lesson(76)
    return f, ic, mo, page


@app.cell
def _(page):
    page.intro(r"""
    A filter runs at every second sample and also at every third sample. At sample
    six both conditions hold. Should the compiler call the filter once or twice?

    ## Look beneath the printed loop

    Each point represents one execution. Two descriptions of the same point still
    denote one point. Running two ordinary loops would execute the intersection
    twice and could also visit samples out of order.

    `loop_tree` exposes immutable instructions. A **scan** visits indices in the
    sorted union of its enabled ranges. A **call** emits one operation using the
    current coordinates. Read the actual range bounds, phase and step from this
    one-dimensional scan. Move its inclusive upper bound and watch where the two
    ranges coincide.
    """)


@app.cell
def _(mo):
    control = mo.ui.slider(
        7, 12, step=1, value=10, show_value=True, label="Last sample"
    )
    mo.as_html(control)
    return (control,)


@app.cell
def _(control, ic, mo):
    n = control.value
    clock = ic.Relation(f"{{A[i]->[i]:0<=i<={n} and (i%2=0 or i%3=0)}}")
    p = ic.Problem(clock.domain(), [])
    s = ic.Schedule.from_map(p, clock)
    p.check(s)
    (scan,) = s.loop_tree(split="whole")
    assert scan.kind == "scan" and scan.body[0].kind == "call"
    lanes = {}
    for lower, upper, phase, step, guards in scan.ranges:
        (((lo, lo_terms), d),) = lower
        (((hi, hi_terms), e),) = upper
        offset, terms = phase
        assert not (guards or terms or lo_terms or hi_terms)
        first = -(-lo // d)
        start = first + (offset - first) % step
        lanes[step] = set(range(start, hi // e + 1, step))
    indices = sorted(lanes[2] | lanes[3])
    actual = [i for tick in s.instantiate().steps for _, [i] in tick]
    assert indices == actual == [i for i in range(n + 1) if i % 2 == 0 or i % 3 == 0]
    mo.show_code()
    return indices, lanes, n


@app.cell
def _(f, indices, lanes, n):
    _shared = lanes[2] & lanes[3]
    _panels = []
    for _start in (0, 6):
        _xs = range(_start, 6 if _start == 0 else n + 1)
        _rows = []
        for _label, _hits in [
            ("Step 2", lanes[2]),
            ("Step 3", lanes[3]),
            ("Call", indices),
        ]:
            _cells = []
            for _i in _xs:
                _marked = _label == "Call" and _i in _shared
                _cells.append(
                    f.td("●", "now" if _marked else "")
                    if _i in _hits
                    else f.td("", "idle")
                )
            _rows.append(f.row(f.th(_label) + "".join(_cells)))
        _title = f"Samples {_xs[0]}–{_xs[-1]}"
        _panels.append(
            f.panel(_title, f.table(_title, ["", *_xs], "".join(_rows), "pipeline"))
        )
    f.study(
        "One call per index, even where ranges overlap",
        f.pair(*_panels),
        f"At {', '.join(map(str, sorted(_shared)))} both ranges request the same call. "
        f"The scan makes {len(indices)} calls in total.",
    )


@app.cell
def _(mo):
    mo.md(r"""
    ## Derive the first index

    Round a lower bound up and an upper bound down. A phase selects the required
    remainder. If the first permitted integer is 5, the phase is 0 and the step is
    3, advance by (0 − 5) mod 3 = 1. The first call is at 6.

    Both ranges include multiples of six. Green marks where duplicate visits
    collapse. At an upper bound of ten we get six even indices and four multiples
    of three, with two in common. There are eight calls.

    This interpreter handles only constant bounds with no guards. In a nested
    loop, outer indices may occur in those expressions. A `let` binds a value
    inside its body and an `if` tests alternatives before entering its body. A
    general emitter must preserve these scopes.
    """)


@app.cell
def _(page):
    page.read(r"""
    See [relative strides](68_fibers.py) and compare [a scan lowered to
    C](24_c.py).
    """)


@app.cell
def _(mo):
    answer = mo.ui.radio(
        ["Two", "Three", "Four"],
        label="With the last sample at 12, how many indices satisfy both conditions?",
    )
    expected = "Three"
    mo.as_html(answer)
    return answer, expected


@app.cell
def _(answer, expected, page):
    page.feedback(
        answer.value,
        expected,
        "The shared indices are 0, 6 and 12.",
        "Include zero as well as the positive multiples of six.",
    )


if __name__ == "__main__":
    app.run()
