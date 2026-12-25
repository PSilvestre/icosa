import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import figures as f
    import icosa as ic
    import marimo as mo
    from classroom import Lesson

    page = Lesson(26)
    return f, ic, mo, page


@app.cell
def _(page):
    page.intro(
        """
    Four threads read the first column of a 4 × 4 tile at the same time.
    Our model has four memory banks. Bank zero holds words 0, 4, 8, …

    If each bank serves one distinct word per round, can one extra
    padding word per row make the whole column available in one round?
    """,
    )


@app.cell
def _(mo):
    mo.md(r"""
    ## Compute an address, then find its bank

    The **pitch** is the distance in words from one row start to the next.
    In row-major storage the word address of (i,j) is `pitch*i + j`.
    Dividing this address by four leaves the bank number as the remainder.

    Without padding, the four addresses are 0, 4, 8 and 12. All four
    threads ask the same bank for different words. Each entry below
    gives the requested word address. Red marks contention. Find a
    pitch that gives every bank one request.
    """)


@app.cell
def _(mo):
    control = mo.ui.slider(
        0, 3, value=0, show_value=True, label="Padding words per row"
    )
    mo.as_html(control)
    return (control,)


@app.cell
def _(loads, pitch, placement):
    from diagrams import trace as _trace

    _requests = {(i, b) for (_, [i, _]), (_, [b]) in placement.pairs()}
    _conflicts = {(i, b) for i, b in _requests if loads[b] > 1}
    _busy = {(4, b) for b, count in enumerate(loads) if count > 1}
    _trace(
        f"{max(loads)}-way contention" if _busy else "One request per bank",
        [f"Bank {b}" for b in range(4)],
        [
            (f"Row {i}", [i * pitch if (i, b) in _requests else None for b in range(4)])
            for i in range(4)
        ]
        + [("Requests", loads)],
        focus=_requests - _conflicts,
        errors=_conflicts | _busy,
    )


@app.cell
def _(control, f, ic, mo):
    pitch = 4 + control.value
    column = ic.Set("{ Cell[i,0] : 0<=i<4 }")
    address = ic.Relation(f"{{ Cell[i,j] -> Word[{pitch}*i+j] }}")
    bank = ic.Relation("{ Word[w] -> Bank[w%4] }")
    placement = address.then(bank).restrict(source=column)
    mo.show_code(f.inspect_plot(placement.plot(domain=column)), position="above")
    return address, column, pitch, placement


@app.cell
def _(address, column, ic, mo, pitch, placement):
    from math import gcd

    loads = [placement.T[ic.Set(f"{{Bank[{b}]}}")].count() for b in range(4)]
    rounds = max(loads)
    assert address[column].count() == 4
    assert sum(loads) == 4 and rounds == gcd(pitch, 4)
    mo.md(f"""
    Each row advances the address by **{pitch} words**. The preimage of
    a bank lists the cells competing for it. Trace a bank back to those cells.

    Words per bank are `{loads}`. The busiest bank needs **{rounds} round(s)**.
    The bank index repeats every `4 / gcd(pitch, 4)` rows.
    This is a simplified model of distinct addresses with no broadcast.
    """)
    return (loads,)


@app.cell
def _(mo):
    mo.md(r"""
    ## Why one word can help

    Only the remainder of the pitch matters to the bank sequence. A pitch
    of five advances by one bank per row and visits all four. A pitch of
    six advances by two and alternates between two banks. The greatest
    common divisor of pitch and bank count gives the number of requests
    per occupied bank here. Padding spends space to reduce contention.
    """)


@app.cell
def _(page):
    page.read(r"""
    Padding changes the address without changing [which threads are
    active](25_cuda.py). Keep the launch fixed when comparing two pitches.
    """)


@app.cell
def _(mo):
    answer = mo.ui.radio(
        ["1", "2", "4"],
        label="With pitch 6, how many rounds would a read of column 1 take?",
    )
    expected = "2"
    mo.as_html(answer)
    return answer, expected


@app.cell
def _(answer, expected, page):
    page.feedback(
        answer.value,
        expected,
        "Adding one to each address rotates the banks. Words 1, 7, 13 and 19 use banks 1, 3, 1 and 3.",
        "Add the column offset after multiplying the row by six. Take each result modulo four.",
    )


if __name__ == "__main__":
    app.run()
