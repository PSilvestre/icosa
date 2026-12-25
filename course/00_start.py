import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    from classroom import Lesson, contents

    return Lesson, contents


@app.cell
def _(Lesson):
    Lesson.read(r"""
    # Polyhedral Compilation with Icosa

    Four photos each need 128 MiB between decoding and resizing.
    Can you finish the job with one buffer? Can you do it faster with two?

    A **polyhedral compiler** represents loop iterations as integer
    points. It connects points that share data and looks for an order
    that respects those connections. Changing the order can change
    which buffers are live at the same time.

    In one loop, decode every photo before resizing any. In another,
    resize each photo as soon as it is decoded. Which version needs
    all four buffers? Build both schedules in [Loop fusion](11_fusion.py)
    and check their [memory requirements](18_memory.py).

    ## How to read a formula

    Read `[N] -> { A[i] : 0 <= i < N }` as “given N, take all visits
    named A with integer index i from 0 to N−1”. For N = 3, write
    A[0], A[1] and A[2] on paper. The colon means “such that”.
    Inside the braces an arrow like `A[i] -> X[i+1]` pairs a visit with
    a location. Follow the arrow from A[2]. How long must X be?

    Start with [integer points](01_sites.py) to learn how a compiler
    represents each operation. Jump to [hardware layouts](26_layouts.py)
    or [tile footprints](29_footprints.py) to explore data movement.
    Each chapter runs independently.

    For the mathematics, work through [integer formulas](42_formulas.py),
    [projection](43_projection.py) and [weighted counts](52_periods.py).
    Then see how a [loop nest](53_extraction.py) gives rise to a model.
    The final programs compute [range maxima](61_ranges.py),
    [stream a filter](62_streaming.py) and [split a row across devices](63_distributed.py).

    For a short path through scheduling, try [timestamps](08_schedules.py),
    [loop transformations](09_transform.py), [Farkas’ lemma](13_farkas.py),
    [solvers](14_solvers.py) and [wavefronts](15_waves.py).
    Follow one dependence from the first proposed order through the
    proof of legality to a parallel execution.

    ## Three experiments with Icosa

    - Follow [two alternating buffers](64_powers.py) for an exact number of steps.
    - Inspect a [fractional vertex](67_vertices.py), then find the [stride of one row](68_fibers.py).
    - [Move a producer](72_rewrites.py), [replicate a read](74_expansion.py) and [insert a private store](75_extension.py).

    Predict the result, change a control, then try the exercise.
    In animated grids, press Play, step forward or back, or drag the slider.
    The printed book shows one step with its explanation.
    Open **Inspect the full Icosa graph** and click an operation to follow its connections.
    Escape clears the selection.
    """)


@app.cell
def _(contents):
    contents()


if __name__ == "__main__":
    app.run()
