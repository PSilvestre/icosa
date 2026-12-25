import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import figures as f
    import icosa as ic
    import marimo as mo
    import systems
    from classroom import Lesson
    from diagrams import trace

    page = Lesson(34)
    return f, ic, mo, page, systems, trace


@app.cell
def _(page):
    page.intro(r"""
    Eight writes produce eight values of 16 bytes. A second loop reads
    them all. Only 16 bytes fit. Can we fix the order without changing
    the computation?

    ## Score a change before accepting it

    A **seed** is an initial schedule. Its time is [phase, i].
    An edit that exchanges phase and iteration gives [i, phase].
    The compiler checks required pairs before scoring an edit. It prefers
    less excess over the cap, then a smaller peak. Start at zero attempts
    and allow one proposal. More attempts need not improve the score.
    """)


@app.cell
def _(mo):
    control = mo.ui.slider(
        0, 5, step=1, value=1, show_value=True, label="Allowed proposals"
    )
    mo.as_html(control)
    return (control,)


@app.cell
def _(control, f, ic, mo, systems, trace):
    import json as _json

    from models import fusion as _fusion

    _spec = _fusion(control.value)
    _report = _json.loads(ic.rank(_json.dumps(_spec)))
    _best = _report["best"]
    _seed = _spec["call"]["improve"]["seed"]
    _fused = {
        "name": "fused",
        "source": {"schedule_map": "{W[i]->[i,0]:0<=i<8; R[i]->[i,1]:0<=i<8}"},
    }
    _spec["call"] = {"rank": {"candidates": [_seed, _fused]}}
    _rank = _json.loads(ic.rank(_json.dumps(_spec)))
    assert _rank["winner"] == "fused"
    result = _report["winner"] is not None
    assert result == (control.value > 0)
    _peak = int(_best["scores"][0])
    assert _peak == (16 if result else 128)
    _problem = ic.Problem(
        ic.Set(_spec["problem"]["domain"]), ic.Relation("{W[i]->R[i]}")
    )
    _clock = ic.Relation(_best["candidate"]["source"]["schedule_map"])
    _initial = ic.Relation(_seed["source"]["schedule_map"])
    _problem.check(_initial)
    _problem.check(_clock)
    _baseline = _report["initial"]
    _rows = [
        ("Seed", [int(_baseline["scores"][0]), int(_baseline["excess"])]),
        ("Best", [_peak, int(_best["excess"])]),
    ]
    _trials = [t["change"]["kind"] for t in _report["trials"]]
    mo.vstack(
        [
            f.study(
                "How many writes wait for a read?",
                f.pair(
                    systems.allocation("Seed", _initial, 16),
                    systems.allocation("Best", _clock, 16),
                ),
                "Read each order left to right, then continue on the next event row. "
                "The boxes mark peak live bytes. Follow write W0 and its last read R0.",
                "Reading each value immediately releases its 16 bytes before the next write."
                if result
                else "With zero proposals the best order is the seed. All eight values coexist at W7.",
            ),
            trace(
                "Storage cost in bytes",
                ["Peak", "Excess"],
                _rows,
                errors={(i, 1) for i, (_, v) in enumerate(_rows) if v[1]},
            ),
            mo.md(f"""
    **Ranking two supplied maps.** When we supply the separate and fused
    maps directly to `rank`, the winner is **{_rank["winner"]}**. Now give
    `improve` only the separate map. Can it discover a fitting map by itself?

    **Proposals** · {", ".join(_trials) or "None"}

    **Fits the pool** · {"Yes" if result else "No"}

    The search reports its best measurement even when no candidate fits.
    Check `winner` before using the map. A zero proposal allowance only
    measures the baseline. A completed local search does not in general
    certify a global optimum. Here one live value gives an independent
    16-byte lower bound.
    """),
            f.inspect_plot(_clock.plot()),
        ]
    )
    return (result,)


@app.cell
def _(page):
    page.read(r"""
    The proposed edit is a form of [loop fusion](11_fusion.py). A shorter live
    range is useful only if all required pairs still point forward.
    """)


@app.cell
def _(mo, result):
    answer = mo.ui.radio(
        ["Yes", "No"], label="Can the best measured map run in this pool?"
    )
    expected = "Yes" if result else "No"
    mo.as_html(answer)
    return answer, expected


@app.cell
def _(answer, expected, page):
    page.feedback(
        answer.value,
        expected,
        "A winning candidate satisfies both order and capacity. A valid order alone can use too much memory.",
        "Compare the best excess with zero.",
    )


if __name__ == "__main__":
    app.run()
