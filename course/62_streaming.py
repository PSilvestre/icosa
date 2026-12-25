import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import icosa as ic
    import marimo as mo
    import diagrams
    from classroom import Lesson

    page = Lesson(62)
    return diagrams, ic, mo, page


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
    its right input exists. Predict peak storage before changing the switch.
    """)


@app.cell
def _(mo):
    control = mo.ui.checkbox(value=False, label="Stream the results")
    mo.as_html(control)
    return (control,)


@app.cell
def _(control, ic, mo):
    samples = [2, 3, 1, 4, 2, 5]
    problem = ic.Problem.parse("""
        domain={ Make[i]:0<=i<6; Use[i]:0<=i<5 }
        read={ Make[i]->Use[i]; Make[i+1]->Use[i] }
    """)
    make, use = ("[i,0]", "[i+1,1]") if control.value else ("[0,i]", "[1,i]")
    clock = ic.Relation(f"{{ Make[i]->{make}:0<=i<6; Use[i]->{use}:0<=i<5 }}")
    schedule = ic.Schedule.from_map(problem, clock)
    problem.check(schedule)
    plan = schedule.instantiate()
    peak = plan.memory({"Make": (4, ["read"])}).peak_bytes
    slots = [None] * (peak // 4)
    out = {}
    events = []
    for step in plan.steps:
        for op, [i] in step:
            k = i % len(slots)
            if op == "Make":
                slots[k] = samples[i] ** 2
            else:
                out[i] = slots[k] + slots[(i + 1) % len(slots)]
            events.append((op[0] + str(i), slots.copy()))
    assert peak == (8 if control.value else 24)
    assert out == {i: samples[i] ** 2 + samples[i + 1] ** 2 for i in range(5)}
    mo.show_code()
    return events, peak, slots


@app.cell
def _(diagrams, events, peak, slots):
    diagrams.trace(
        f"Slot contents after each Make or Use · peak {peak} bytes",
        [name for name, _ in events],
        [(f"Slot {k}", [row[k] for _, row in events]) for k in range(len(slots))],
        focus={
            (k, t)
            for t, (name, _) in enumerate(events)
            for k in range(len(slots))
            if name.startswith("M") and int(name[1:]) % len(slots) == k
        },
    )


@app.cell
def _(mo):
    mo.md(r"""
    ## Check the overwrite separately

    Green marks a write. A square stays visible until overwritten, even after its
    last use. In the streaming order, Make[1] precedes Use[0] at the same outer
    tick. Use[0] finishes before Make[2] writes slot zero.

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
