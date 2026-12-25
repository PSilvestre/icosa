import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import figures as f
    import icosa as ic
    import marimo as mo
    from classroom import Lesson

    page = Lesson(25)
    return f, ic, mo, page


@app.cell
def _(page):
    page.intro(
        """
    Double ten array elements. A launch uses whole blocks of threads.
    With four threads per block, which threads must do nothing?

    This example builds a small CUDA kernel from a launch geometry.
    We check its index map on the CPU. No GPU is required.
    """,
    )


@app.cell
def _(mo):
    mo.md(r"""
    ## Map a two-dimensional launch onto one array

    A **block** is a group of threads. Number the blocks b and the threads
    within each block t, starting at zero. With B threads per block, index
    `B*b + t` skips the earlier blocks and adds the local position.

    Rows are blocks and columns are local thread numbers. First read
    the index each lane computes. Then apply the guard. Crosses mark
    threads that launch but must skip the store. Compare block sizes four
    and five.
    """)


@app.cell
def _(mo):
    control = mo.ui.slider(2, 6, value=4, show_value=True, label="Threads per block")
    mo.as_html(control)
    return (control,)


@app.cell
def _(active, blocks, f, lanes, threads):
    _outputs = {tuple(p): j for (_, p), (_, [j]) in active.pairs()}

    def _grid(title, guarded):
        rows = []
        for b in range(blocks):
            cells = []
            for t in range(threads):
                if (b, t) in _outputs:
                    cells.append(f.td(_outputs[b, t], "now" if guarded else "done"))
                else:
                    cells.append(f.td("×" if guarded else b * threads + t, "bad"))
            rows.append(f.row(f.th(b) + "".join(cells)))
        return f.panel(title, f.table(title, ["b ↓", *range(threads)], "".join(rows)))

    f.study(
        "Which threads pass the store guard?",
        f.pair(
            _grid(f"{lanes.count()} launched lanes", False),
            _grid(f"{len(_outputs)} lanes that store", True),
        ),
        "A launched lane stores only when its index is below 10. "
        f"The guard excludes {lanes.count() - len(_outputs)} lanes.",
    )


@app.cell
def _(control, f, ic, mo):
    threads = control.value
    blocks = (10 + threads - 1) // threads
    lanes = ic.Set(f"{{ Lane[b,t] : 0<=b<{blocks} and 0<=t<{threads} }}")
    mapping = ic.Relation(f"{{ Lane[b,t] -> X[{threads}*b+t] : {threads}*b+t < 10 }}")
    active = mapping.restrict(source=lanes)
    assert active.is_injective() and active.is_single_valued()
    assert active.range() == ic.Set("{ X[i] : 0<=i<10 }")
    mo.show_code(f.inspect_plot(active.plot(domain=lanes)), position="above")
    return active, blocks, lanes, threads


@app.cell
def _(active, blocks, lanes, mo, threads):
    idle = lanes - active.domain()
    assert idle.count() == blocks * threads - 10
    source = f"""__global__ void twice(const unsigned *x, unsigned *out) {{
    unsigned i = blockIdx.x * blockDim.x + threadIdx.x;
    if (i < 10) out[i] = 2u * x[i];
}}
// Launch with twice<<<{blocks}, {threads}>>>(x, out)"""
    mo.md(
        f"""
    **{blocks} blocks × {threads} threads** gives {idle.count()} idle threads.
    The index map is injective, so each output has a unique writer.
    We assume separate input and output buffers.
    """
        + f"\n\n```cpp\n{source}\n```"
    )
    return idle, source


@app.cell
def _(mo):
    mo.md("""
    Here the block size is fixed before we build the relation.
    Multiplication by that constant is affine. Multiplying two variables
    would take us outside this model. Icosa's Rust CUDA backend uses
    the same guard principle for maps and interval recurrences.
    """)


@app.cell
def _(mo):
    mo.md(r"""
    ## Three checks before launching

    The guard keeps every write in bounds. A **single-valued** map gives
    each active thread one destination. An **injective** map prevents two
    threads from writing the same destination. Finally, equality of the
    range with the intended array proves no element was missed. Checking
    only the number of threads would miss both holes and collisions.
    """)


@app.cell
def _(page):
    page.read(r"""
    Once the active threads are known, the [layout of their
    addresses](26_layouts.py) determines whether they compete for a memory
    bank.
    """)


@app.cell
def _(mo, threads):
    answer = mo.ui.radio(
        ["0", "1", "2", "4"],
        label="With the same block size, how many threads sit idle if the array has 11 entries?",
    )
    expected = str((-11) % threads)
    mo.as_html(answer)
    return answer, expected


@app.cell
def _(answer, expected, page):
    page.feedback(
        answer.value,
        expected,
        "Round 11 up to the next whole block and subtract 11.",
        "A block still launches every thread, even if the guard rejects one.",
    )


if __name__ == "__main__":
    app.run()
