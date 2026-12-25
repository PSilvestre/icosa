import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import figures as f
    import icosa as ic
    import marimo as mo
    from classroom import Lesson

    page = Lesson(27)
    return f, ic, mo, page


@app.cell
def _(page):
    page.intro(
        """
    Two devices split eight entries of `X`. Device 0 owns the first four.
    Device 1 owns the rest. Each device computes `Y` at the same indices it owns.

    ```python
    Y[i] = X[i-1] + X[i] + X[i+1]   # skip missing neighbors at the ends
    ```

    Which values must cross the device boundary?
    """,
    )


@app.cell
def _(mo):
    mo.md(r"""
    ## Separate ownership from availability

    A **shard** is the part of an array assigned to one device. The owner
    of an element is fixed in this example. Another device may already
    hold a copy. To plan communication, ask which input words are still
    missing where the output will run.

    Output 3 belongs to device 0, but its right neighbour is on device 1.
    Output 4 faces the opposite problem. In each row a dot marks a needed
    local input. A red label names the device that must send a missing
    word before computation.
    """)


@app.cell
def _(mo):
    control = mo.ui.checkbox(
        value=False, label="Start with a local copy of each neighboring boundary value"
    )
    mo.as_html(control)
    return (control,)


@app.cell
def _(f, local, needed, owner):
    _want = {(d, i) for (_, [d]), (_, [i]) in needed.pairs()}
    _have = {(d, i) for (_, [d]), (_, [i]) in local.pairs()}
    _source = {i: d for (_, [i]), (_, [d]) in owner.pairs()}
    _rows = []
    for _d in range(2):
        _cells = []
        for _i in range(8):
            if (_d, _i) not in _want:
                _cells.append(f.td("", "idle"))
            elif (_d, _i) in _have:
                _cells.append(f.td("●", "done"))
            else:
                _cells.append(f.td(f"D{_source[_i]}", "bad"))
        _rows.append(f.row(f.th(f"D{_d}") + "".join(_cells)))
    _messages = [f"X[{i}] from D{_source[i]} to D{d}" for d, i in sorted(_want - _have)]
    f.study(
        "Which device supplies each missing word?",
        f.table("Receivers by input index", ["X[i]", *range(8)], "".join(_rows)),
        "Each row is a receiver. ● means local. A device ID names the sender.",
        " · ".join(_messages) or "The local copies cover both boundary reads.",
    )


@app.cell
def _(control, f, ic, mo):
    compute = ic.Relation("{ Y[i] -> Device[floor(i/4)] : 0<=i<8 }")
    owner = ic.Relation("{ X[i] -> Device[floor(i/4)] : 0<=i<8 }")
    reads = ic.Relation("{ Y[i] -> X[j] : 0<=i<8 and 0<=j<8 and i-1<=j<=i+1 }")
    needed = compute.T.then(reads)
    local = owner.T
    if control.value:
        local = local | ic.Relation("{ Device[0]->X[4]; Device[1]->X[3] }")
    missing = needed - local
    mo.show_code(f.inspect_plot(missing.plot()), position="above")
    return local, missing, needed, owner


@app.cell
def _(control, ic, local, missing, mo, needed, owner):
    required = {0: set(range(5)), 1: set(range(3, 8))}
    for _d in range(2):
        _device = ic.Set(f"{{ Device[{_d}] }}")
        assert {j for _, (j,) in needed[_device].points()} == required[_d]
    transfers = missing.then(owner)
    assert transfers.is_empty() == control.value
    if not control.value:
        assert transfers == ic.Relation(
            "{ Device[0]->Device[1]; Device[1]->Device[0] }"
        )
    assert len(missing.pairs()) == (0 if control.value else 2)
    mo.md(f"""
    Reverse the compute map to start at a device. Follow its outputs to
    their input reads, then subtract local values. Each remaining arrow
    names a receiver and a missing input.

    **{len(missing.pairs())} words to fetch** with {len(local.pairs())} stored copies.
    A replica saves communication in this step only if it is already up to date.
    The one-cell fringe is often called a *halo*.
    """)


@app.cell
def _(mo):
    mo.md(r"""
    ## From missing data to messages

    Composing each missing input with its owner gives a receiver and a
    sender. The pair tells us who must communicate, but loses the identity
    of the word. Keep the missing-input relation to build the payload.
    If an earlier stage already sent a boundary value and nobody changed it,
    a second transfer would be redundant.
    """)


@app.cell
def _(page):
    page.read(r"""
    A missing pixel is a [tile input](29_footprints.py) owned by a different
    device. Can two requests for that pixel share one transfer?
    """)


@app.cell
def _(mo):
    answer = mo.ui.radio(
        ["One", "Two", "Four", "Eight"],
        label="Start without replicas. If each output reads two neighbors on each side, how many words cross?",
    )
    expected = "Four"
    mo.as_html(answer)
    return answer, expected


@app.cell
def _(answer, expected, page):
    page.feedback(
        answer.value,
        expected,
        "Device 0 needs X[4] and X[5]. Device 1 needs X[2] and X[3].",
        "Count distinct missing input indices once per receiving device.",
    )


if __name__ == "__main__":
    app.run()
