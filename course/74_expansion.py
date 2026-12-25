import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import icosa as ic
    import marimo as mo
    import diagrams
    from classroom import Lesson

    page = Lesson(74)
    return diagrams, ic, mo, page


@app.cell
def _(page):
    page.intro(r"""
    Two workers need the same calibration value. Instead of loading it once and
    broadcasting the result, let each worker load it. A later operation B may
    release the input. What must be true of **every** copy?

    ## Trace a replica to its source

    Originally A reads M and must precede B. A **contraction** maps each new
    instance back to the original instance it represents. Map X[0] and X[1] to A,
    and B to itself. Pulling back the reads makes both copies read M.

    Bind the original access facts before rewriting the schedule. Start with
    B between the copies. Identify the broken edge, then move B to the end
    and check the repair.
    """)


@app.cell
def _(mo):
    control = mo.ui.checkbox(value=True, label="Release M between the two loads")
    mo.as_html(control)
    return (control,)


@app.cell
def _(control, ic, mo):
    order = ic.Relation("{A[]->B[]}")
    work = ic.Set("{A[];B[]}")
    p = ic.Problem(work, order)
    old = ic.Schedule.from_map(p, ic.Relation("{A[]->[0];B[]->[1]}"))
    read = ic.Relation("{A[]->M[]}")
    memory = ic.Set("{M[]}")
    effects = ic.Accesses(reads=read, entry=memory)
    bound = old.bind_effects(effects.analyze(work, old.times))
    back = ic.Relation("{X[i]->A[]:0<=i<2; B[]->B[]}")
    new_reads = ic.Accesses(reads=back.then(read), entry=memory)
    clock = ic.Relation(
        "{X[i]->[2i];B[]->[1]}" if control.value else "{X[i]->[i];B[]->[2]}"
    ).restrict(back.domain())
    candidate = ic.Schedule.from_map(ic.Problem(back.domain(), []), clock)
    facts = new_reads.analyze(back.domain(), candidate.times)
    needed = back.then(order).then(back.T)
    missing = needed - candidate.order()
    try:
        expanded = bound.rewrite([ic.Rewrite.expand(candidate, back, facts)])
    except ic.Violation as error:
        assert (error.before, error.after) in missing.pairs()
    else:
        assert missing.is_empty()
        assert expanded.has_effects and expanded.guarantees(needed)
    assert missing.is_empty() == (not control.value)
    mo.show_code()
    return clock, missing


@app.cell
def _(clock, diagrams, missing):
    _names = {
        t: name + "".join(map(str, indices))
        for (name, indices), (_, [t]) in clock.pairs()
    }
    _late = {name + str(i) for (name, [i]), _ in missing.pairs()}
    diagrams.trace(
        "Proposed execution · B releases the input",
        range(3),
        [("Safe", ["X0", "X1", "B"]), ("Trial", [_names[t] for t in range(3)])],
        focus={(0, 2)} | {(1, t) for t, name in _names.items() if name == "B"},
        errors={(1, t) for t, name in _names.items() if name in _late},
    )


@app.cell
def _(mo):
    mo.md(r"""
    ## One early replica is insufficient

    Follow the contraction from a new load to A, the old edge from A to B, then
    the inverse contraction back to the new B. Both X[0] → B and X[1] → B are
    required. If B runs at tick one, X[1] is late. The red cell identifies the
    pair reported by the checker when it rejects the rewrite.

    A transformation also needs a finite set of replicas covering every original
    instance and compatible effects. Repeating an ordinary read of unchanged input
    can be safe. Repeating a write or an observable side effect needs a different
    argument and is excluded here.

    Binding effects makes the access model part of the checked schedule. Saving
    just a time map would lose that evidence. Schedule JSON therefore rejects a
    schedule carrying bound effects.
    """)


@app.cell
def _(page):
    page.read(r"""
    Compare [adding a genuinely new event](75_extension.py) with [recomputing a
    tile boundary](30_recomputation.py).
    """)


@app.cell
def _(mo):
    answer = mo.ui.radio(
        ["X[0] before B", "X[1] before B"],
        label="With B at tick one, which edge fails?",
    )
    expected = "X[1] before B"
    mo.as_html(answer)
    return answer, expected


@app.cell
def _(answer, expected, page):
    page.feedback(
        answer.value,
        expected,
        "The second copy runs at tick two, after release.",
        "Compare each load time with the release time.",
    )


if __name__ == "__main__":
    app.run()
