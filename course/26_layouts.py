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

    page = Lesson(26)
    return f, ic, mo, page, systems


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

    With no padding, the four addresses are 0, 4, 8 and 12. All four
    leave remainder zero. Compare the same reads with one and two extra
    words per row. Which layout lets all four threads read at once?
    """)


@app.cell
def _(mo):
    control = mo.ui.slider(
        0, 3, value=0, show_value=True, label="Padding to inspect (words per row)"
    )
    mo.as_html(control)
    return (control,)


@app.cell
def _(layouts, pitch, systems):
    systems.banks(layouts, pitch)


@app.cell
def _(control, f, ic, mo):
    from math import gcd

    pitch = 4 + control.value
    column = ic.Set("{ Cell[i,0] : 0<=i<4 }")
    bank = ic.Relation("{ Word[w] -> Bank[w%4] }")
    layouts = {}
    for _p in (4, 5, max(6, pitch)):
        _address = ic.Relation(f"{{ Cell[i,j] -> Word[{_p}*i+j] }}")
        _words = _address[column]
        _requests = bank.restrict(source=_words)
        _pairs = sorted((w, b) for (_, [w]), (_, [b]) in _requests.pairs())
        _loads = [_requests.T[ic.Set(f"{{ Bank[{b}] }}")].count() for b in range(4)]
        assert len(_pairs) == 4 and max(_loads) == gcd(_p, 4)
        layouts[_p] = _pairs
        if _p == pitch:
            _placement = _address.then(bank).restrict(source=column)
    f.inspect_plot(_placement.plot(domain=column))
    return layouts, pitch


@app.cell
def _(mo):
    mo.md(r"""
    ## Why one word can help

    At pitch five the addresses are 0, 5, 10 and 15. Their remainders
    are 0, 1, 2 and 3, so every bank can serve its word in the first
    round. At pitch six the remainders alternate between 0 and 2.
    Both banks need a second round. More padding can make a read slower.

    Here the bank sequence repeats every `4 / gcd(pitch, 4)` rows.
    Over four rows the busiest bank serves `gcd(pitch, 4)` distinct words.
    This counts rounds under the one-word-per-bank rule. It does not
    predict elapsed time on a particular GPU.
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
