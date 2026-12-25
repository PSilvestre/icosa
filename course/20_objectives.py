import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import figures as f
    import icosa as ic
    import marimo as mo
    from classroom import Lesson

    page = Lesson(20)
    return f, ic, mo, page


@app.cell
def _(page):
    page.intro(
        """
    Four photos must decode in order. An independent gallery banner could
    appear near the first photo for a quick preview or near the last for a
    coordinated reveal. Can one schedule satisfy both preferences perfectly?
    """,
    )


@app.cell
def _(mo):
    mo.md(r"""
    ## Separate a rule from a preference

    The decoder has to visit the photos in order. That is a **hard
    constraint**. Putting the banner beside a particular photo is a
    **goal**. A positive gap is allowed but costs more than a zero gap.

    Place the decodes at times 0 through 3. For each possible banner
    time, count steps to the first photo and to the last. Green marks the
    column the solver picked. Can a heavier weight in a lower tier move it?
    """)


@app.cell
def _(mo):
    control = mo.ui.checkbox(value=False, label="Give the final reveal first priority")
    mo.as_html(control)
    return (control,)


@app.cell
def _(control, f, plan):
    _selected = plan.observations["preview"].gap
    _first = "Reveal" if control.value else "Preview"
    _rows = []
    for _goal, _position in [("Preview", 0), ("Reveal", 3)]:
        _tier = 1 if _goal == _first else 2
        _cells = "".join(
            f.td(abs(t - _position), "now" if t == _selected else "") for t in range(4)
        )
        _rows.append(f.row(f.th(f"{_goal} · tier {_tier}") + _cells))
    f.study(
        f"{_first} has first priority",
        f.table("Gaps in steps", ["Banner at", *range(4)], "".join(_rows), "order"),
        f"The banner goes at step {_selected}. Each column gives both gaps in steps.",
        "Changing tier order changes which gap must reach zero. Raising the weight "
        "in tier 2 only affects ties left by tier 1.",
    )


@app.cell
def _(control, ic, mo):
    _problem = ic.Problem.parse("""
        domain={ Decode[i]:0<=i<4; Banner[0] }
        chain={ Decode[i]->Decode[i+1] }
        preview={ Decode[0]~Banner[0] }
        reveal={ Decode[3]~Banner[0] }
    """)
    _first = "reveal" if control.value else "preview"
    _second = "preview" if control.value else "reveal"
    _goals = ic.Goals().tier({_first: 1}).tier({_second: 100})
    _schedule = _problem.solve(ic.Solver.shared(goals=_goals))
    _problem.check(_schedule)
    plan = _schedule.instantiate()
    assert plan.observations[_first].gap == 0
    assert plan.observations[_second].gap == 3
    mo.md(f"""
    The arrow in `Decode[i] → Decode[i+1]` requires order. A tilde in
    `Decode[0] ~ Banner[0]` asks for proximity. The shared clock advances
    one tick per photo. Each preference costs the absolute gap in ticks.

    ```python
    goals = ic.Goals().tier({{"{_first}": 1}}).tier({{"{_second}": 100}})
    schedule = problem.solve(ic.Solver.shared(goals=goals))
    problem.check(schedule)
    ```

    A **tier** sets priority. Weights trade off costs within a tier.
    The second tier only breaks ties left by the first.
    """)
    return (plan,)


@app.cell
def _(f, plan):
    f.inspect_plot(plan.plot())


@app.cell
def _(mo, plan):
    mo.md(f"""
    **Preview gap** {plan.observations["preview"].gap} ·
    **Reveal gap** {plan.observations["reveal"].gap}

    The measured gaps count occupied outer steps. A zero gap puts two
    events in one step. They can still execute in sequence within it.
    """)


@app.cell
def _(mo):
    mo.md(r"""
    ## Compare two solutions in priority order

    With preview first, putting the banner at step 0 costs (0, 300) after
    weighting the tiers. Step 1 costs (1, 200). Compare the first entries
    before looking at the second. The first solution wins. Adding the two
    entries instead would represent a different objective. A scheduler
    needs to know which tradeoffs it is allowed to make.
    """)


@app.cell
def _(page):
    page.read(r"""
    What if we have no fixed priority? Keeping the [Pareto
    frontier](21_frontier.py) lets us delay the decision until the machine is
    known.
    """)


@app.cell
def _(control, mo):
    expected = "Decode[3]" if control.value else "Decode[0]"
    answer = mo.ui.radio(
        ["Decode[0]", "Decode[3]", "Neither"],
        label="If the second weight rose to 1,000, which decode would share the banner’s step?",
    )
    mo.as_html(answer)
    return answer, expected


@app.cell
def _(answer, expected, page):
    page.feedback(
        answer.value,
        expected,
        "A zero gap is possible for the first preference, so it wins at any second-tier weight.",
        "Check whether the two weights belong to the same tier.",
    )


if __name__ == "__main__":
    app.run()
