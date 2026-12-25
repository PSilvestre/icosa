import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import figures as f
    import icosa as ic
    import marimo as mo
    from classroom import Lesson

    page = Lesson(18)
    return f, ic, mo, page


@app.cell
def _():
    photo_mib = 128
    return (photo_mib,)


@app.cell
def _(page, photo_mib):
    page.intro(
        f"""
    Four photos each need a {photo_mib} MiB scratch buffer from `Decode[i]`
    through the end of `Resize[i]`. After filling a queue, we resize
    one photo and decode one more. Which queue depths fit in 256 MiB?
    """,
    )


@app.cell
def _(mo):
    mo.md(r"""
    ## When does a buffer become free?

    A **live range** runs from the moment a value is produced through its
    last use. The queue depth counts decoded photos that can be waiting
    at once. A **ring buffer** assigns photo i to slot i modulo the
    slot count. With two slots, photos 0 and 2 share slot 0 and photos
    1 and 3 share slot 1.

    Read the events from left to right. D writes a slot and R reads it.
    A red cross means a decode would overwrite a photo that has not been
    resized yet. Try depth three and shrink the trial pool until a value
    is lost. Icosa separately computes the space the schedule needs.
    """)


@app.cell
def _(mo):
    control = mo.ui.slider(1, 4, step=1, value=2, show_value=True, label="Queue depth")
    mo.as_html(control)
    return (control,)


@app.cell
def _(mo):
    capacity = mo.ui.slider(1, 4, value=2, show_value=True, label="Trial slots")
    mo.as_html(capacity)
    return (capacity,)


@app.cell
def _(capacity, control, plan):
    from diagrams import trace as _trace

    _events = [(name, i) for step in plan.steps for name, [i] in step]
    _count = capacity.value
    _live = [None] * _count
    _slots = [[] for _ in range(_count)]
    _lost = set()
    for _t, (_op, _i) in enumerate(_events):
        _s = _i % _count
        if _op == "Decode":
            if _live[_s] is not None:
                _lost.add((_s, _t))
            _live[_s] = _i
        for _k in range(_count):
            _slots[_k].append("×" if (_k, _t) in _lost else _live[_k])
        if _op == "Resize" and _live[_s] == _i:
            _live[_s] = None
    assert bool(_lost) == (_count < control.value)
    _trace(
        "Trial allocation by slot",
        [f"{op[0]}{i}" for op, i in _events],
        [(f"Slot {k}", values) for k, values in enumerate(_slots)],
        errors=_lost,
    )


@app.cell
def _(control, ic, photo_mib):
    _k = control.value
    _problem = ic.Problem.parse(f"""
        domain={{ Decode[i]:0<=i<4; Resize[i]:0<=i<4 }}
        decode={{ Decode[i]->Decode[i+1] }}
        resize={{ Resize[i]->Resize[i+1] }}
        read={{ Decode[i]->Resize[i] }}
        fill={{ Decode[i+{_k - 1}]->Resize[i] }}
        space={{ Resize[i]->Decode[i+{_k}] }}
    """)
    plan = _problem.linearize()
    storage = plan.memory({"Decode": (photo_mib << 20, ["read"])})
    assert storage.peak_bytes == _k * (photo_mib << 20)
    assert storage.capacities == [photo_mib << 20] * _k
    return plan, storage


@app.cell
def _(mo, photo_mib, storage):
    mo.md(f"""
    For depth `k`, resize photo `i` after decoding `i+k-1` and before
    decoding `i+k`, whenever those photos exist. Only **read** keeps
    the pixels alive. The other rules control the order.

    ```python
    plan = problem.linearize()
    storage = plan.memory({{"Decode": ({photo_mib} << 20, ["read"])}})
    ```

    Peak live storage is **{storage.peak_bytes >> 20} MiB** in
    **{len(storage.capacities)} slots**. Each bar starts at a decode and
    lasts through the final read of a photo. When the bar ends, the next
    decode can reuse that slot.
    """)


@app.cell
def _(f, photo_mib, storage):
    _events = [(name, i) for step in storage.steps for (name, [i]), _ in step]
    _times = {event: t for t, event in enumerate(_events)}
    _mib = [0] * len(_events)
    _marks = []
    for _i in range(4):
        _start = _times["Decode", _i]
        _end = _times["Resize", _i]
        _y = 34 + 30 * _i
        _marks.append(f.text(53, _y + 15, f"Photo {_i}", "", "end"))
        _marks.append(
            f.rect(64 + 36 * _start, _y, 36 * (_end - _start + 1) - 4, 20, "#006552")
        )
        for _t in range(_start, _end + 1):
            _mib[_t] += photo_mib
    assert max(_mib) << 20 == storage.peak_bytes
    _peak = _mib.index(max(_mib))
    _marks.append(f.text(53, 175, "MiB", "bold", "end"))
    for _t, (_op, _i) in enumerate(_events):
        _x = 80 + 36 * _t
        _marks.append(f.text(_x, 18, f"{_op[0]}{_i}"))
        _marks.append(f.text(_x, 175, _mib[_t], "warning" if _t == _peak else ""))
    _marks.append(f.dot(80 + 36 * _peak, 187, 4, "#a12c16"))
    f.study(
        "When do the most buffers coexist?",
        f.svg(352, 196, "Photo lifetimes and live MiB by event", "".join(_marks)),
        f"The dot marks the first peak. {_events[_peak][0]} {_events[_peak][1]} "
        f"brings live storage to <b>{_mib[_peak]} MiB</b>.",
    )


@app.cell
def _(f, ic, plan, storage):
    f.inspect_plot(ic.plot(plan, storage))


@app.cell
def _(mo):
    mo.md(r"""
    ## Peak live bytes and reserved bytes

    Peak live bytes count values needed at the same instant. Reserved bytes
    count the capacities of all allocated slots. For equal photos the two
    numbers agree here. If three decodes finish before the first resize,
    the three photos must coexist. No choice of slot numbers can fit them
    into two slots. Reusing the first slot works only after its resize.
    """)


@app.cell
def _(page):
    page.read(r"""
    The two extremes arise naturally when we [fuse two loops](11_fusion.py).
    To check whether a specific slot assignment works, [audit the ring
    buffer](36_storage.py).
    """)


@app.cell
def _(mo, storage):
    expected = "Fits" if storage.reserved_bytes <= (256 << 20) else "Over budget"
    answer = mo.ui.radio(
        ["Fits", "Over budget"],
        label="Can a 256 MiB pool supply the reserved slots at this depth?",
    )
    mo.as_html(answer)
    return answer, expected


@app.cell
def _(answer, expected, page):
    page.feedback(
        answer.value,
        expected,
        "Two 128 MiB slots fit. Here equal sizes let the reserved capacity match the live peak.",
        "Count slots needed at the same time. A freed slot can serve a later photo.",
    )


if __name__ == "__main__":
    app.run()
