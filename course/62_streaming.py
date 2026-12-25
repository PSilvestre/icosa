import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import icosa as ic
    import marimo as mo
    import systems
    from classroom import Lesson

    page = Lesson(62)
    return ic, mo, page, systems


@app.cell
def _(page):
    page.intro(r"""
    Square six input samples and add neighbouring squares. The first output for 2,
    3, 1 is 4 + 9 = 13. The second is 9 + 1 = 10. Can we reuse the slot holding 4
    for the square of 1?

    ## Write the two uses backwards

    Make[i] produces one square. Use[i] needs Make[i] and Make[i+1]. Thus Make[1]
    must survive **both** Use[0] and Use[1]. Assume four bytes per square. We
    count only the temporary storage for squares.

    First run all producers and then all consumers. Next, emit each sum as soon as
    its right input exists. Find the same output in both schedules and
    compare how long its inputs stay live.
    """)


@app.cell
def _(mo):
    control = mo.ui.slider(0, 4, value=0, show_value=True, label="Inspect use U")
    mo.as_html(control)
    return (control,)


@app.cell
def _(batch, control, samples, stream, systems):
    systems.streaming(samples, batch, stream, control.value)


@app.cell
def _(ic, mo):
    samples = [2, 3, 1, 4, 2, 5]
    problem = ic.Problem.parse("""
        domain={ Make[i]:0<=i<6; Use[i]:0<=i<5 }
        read={ Make[i]->Use[i]; Make[i+1]->Use[i] }
    """)

    def _run(make, use):
        clock = ic.Relation(f"{{ Make[i]->{make}:0<=i<6; Use[i]->{use}:0<=i<5 }}")
        schedule = ic.Schedule.from_map(problem, clock)
        problem.check(schedule)
        plan = schedule.instantiate()
        ticks = {(op, i): stamp[0] for (op, [i]), (_, stamp) in clock.pairs()}
        peak = plan.memory({"Make": (4, ["read"])}).peak_bytes
        slots = [None] * (peak // 4)
        out = {}
        events = []
        for step in plan.steps:
            for op, [i] in step:
                k = i % len(slots)
                other = (i + 1) % len(slots)
                if op == "Make":
                    assert slots[k] is None
                    slots[k] = samples[i] ** 2
                else:
                    out[i] = slots[k] + slots[other]
                events.append((ticks[op, i], op, i, slots.copy()))
                if op == "Use":
                    slots[k] = None
                    if i == len(samples) - 2:
                        slots[other] = None
        assert out == {i: samples[i] ** 2 + samples[i + 1] ** 2 for i in range(5)}
        return peak, events, out

    batch = _run("[0,i]", "[1,i]")
    stream = _run("[i,0]", "[i+1,1]")
    assert batch[0] == 24 and stream[0] == 8
    assert [(t, op, i) for t, op, i, _ in stream[1]] == [
        (0, "Make", 0),
        *(event for t in range(1, 6) for event in [(t, "Make", t), (t, "Use", t - 1)]),
    ]
    mo.show_code()
    return batch, samples, stream


@app.cell
def _(mo):
    mo.md(r"""
    ## Check the overwrite separately

    The double underline marks the last read. A blank slot is free. Releasing
    it does not erase the bytes. It means no future sum needs that value.
    In the streaming order, Make[1] precedes Use[0] at the same outer tick.
    Use[0] finishes before Make[2] writes slot zero.

    In general Make[i+2] reuses the slot of Make[i]. Its last possible reader
    Use[i] ran at tick i+1. This proves the modulo allocation safe. One slot would
    fail because a sum needs two different squares at once.

    The clock check establishes production before consumption. The separate
    argument establishes that reuse cannot destroy an operand. Peak bytes alone
    would not prove a particular assignment of slots safe.
    """)


@app.cell
def _(page):
    page.read(r"""
    Compare [ring buffers](18_memory.py) with [loop fusion](11_fusion.py).
    """)


@app.cell
def _(mo):
    answer = mo.ui.radio(
        ["After Use[0]", "After Use[1]"],
        label="When can Make[1] be overwritten in the streaming order?",
    )
    expected = "After Use[1]"
    mo.as_html(answer)
    return answer, expected


@app.cell
def _(answer, expected, page):
    page.feedback(
        answer.value,
        expected,
        "Output 1 also reads square 1.",
        "List both pairs containing square 1.",
    )


if __name__ == "__main__":
    app.run()
