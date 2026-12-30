import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import marimo as mo
    from lesson import navigation, show, solution

    return mo, navigation, show, solution


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    # 1. Sets

    The polyhedral model describes each iteration of a loop as a point with integer
    coordinates. A whole loop is then a set of points. This notebook shows how to
    write such sets, plot them and combine them.

    ## Affine expressions

    A **quasi-affine expression** is built from integer constants, variables and
    parameters. A **parameter** is an unknown integer that stays fixed, such as the
    size `N` of an array.

    | Operation | Example |
    |:--|:--|
    | Addition and subtraction | `i + j - 1` |
    | Multiplication by a constant | `3i` |
    | Division by a positive constant, rounded down | `floor(i/2)` |
    | Remainder of a division by a positive constant | `i % 3` |

    - Valid: `42`, `N - 1`, `3i + 4`, `floor((i + N)/2)`
    - Invalid: `i*j`, `N*i`, `5/N`, `i % j`

    You cannot multiply two unknowns, and you cannot divide by an unknown. Because of
    this restriction, it is always possible to decide whether a set is empty and
    whether two sets are equal.

    Two rules differ from C. `i % 3` is always 0, 1 or 2, even when `i` is negative.
    `i/2` without `floor` is an exact division, so `i/2 = 1` holds only for `i = 2`.
    """)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Presburger formulas

    A **Presburger formula** is a condition on integers. It compares quasi-affine
    expressions and combines the comparisons.

    | Part | Notation |
    |:--|:--|
    | Comparisons | `<`, `<=`, `=`, `!=`, `>=`, `>` |
    | Boolean operations | `and`, `or`, `not`, `implies` |
    | There is an integer `k` such that | `exists k : i = 3k` |

    - Valid: `0 <= i and i < N`
    - Invalid: `i + 1`, because it is a number and not a condition
    """)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Sets

    A **Presburger set** contains the integer vectors that satisfy a formula $p$:

    $$S = \{\, \vec{v} \in \mathbb{Z}^n \mid p(\vec{v}) \,\}$$

    In Icosa, write a tuple, a colon and the formula. The tuple can have a name, here `A`.
    """)


@app.cell
def _(show):
    import icosa as ic

    show()
    return (ic,)


@app.cell
def _(ic, show):
    triangle = ic.Set("{ A[i,j] : 0 < i < j < 8 }")
    show(triangle)
    return (triangle,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    Icosa prints the same set in another form. For integers, `0 < i` and `1 <= i` are
    the same condition, and so are `i < j` and `i + 1 <= j`.

    `plot()` draws one dot per point. The first coordinate `i` runs to the right and
    the second coordinate `j` runs upwards.
    """)


@app.cell
def _(show, triangle):
    show(triangle.plot())


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    `count()` returns the number of points and `points()` lists them. Both need a finite
    set, and so does `plot()`.
    """)


@app.cell
def _(ic, show):
    small = ic.Set("{ A[i,j] : 0 < i < j < 4 }")
    show(small.count())
    return (small,)


@app.cell
def _(show, small):
    show(small.points())


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Shapes from inequalities

    An inequality without `floor` or `%` keeps all points on one side of a line,
    including the line itself. This region is a **half-space**. Here is `i <= j` inside
    a square window. `0 <= i,j < 8` puts the same bounds on `i` and on `j`.
    """)


@app.cell
def _(ic, show):
    window = ic.Set("{ A[i,j] : 0 <= i,j < 8 }")
    above = ic.Set("{ A[i,j] : i <= j }")
    show((window & above).plot())
    return (window,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    Joining inequalities with `and` intersects their half-spaces. The result is a
    **polyhedron**, and the set contains its integer points. A polyhedron is
    **convex**: the straight line between two of its points never leaves it.

    To describe a convex shape, write one inequality for each edge.

    **Exercise.** Define and plot a triangle with 4 rows. The bottom row has 7 points and
    starts at (0, 0).

    ```
          x
        x x x
      x x x x x
    x x x x x x x
    ```
    """)


@app.cell(hide_code=True)
def _(ic, solution):
    upward = ic.Set("{ A[i,j] : 0 <= j and j <= i and i + j <= 6 }")
    solution(
        upward.plot(),
        "The bottom edge gives `0 <= j`. The left edge passes through (0,0) and (3,3), "
        "where `i = j`, and the shape lies to its right, so `j <= i`. The right edge "
        "passes through (3,3) and (6,0), where `i + j = 6`, so `i + j <= 6`.",
    )


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    **Exercise.** Define and plot a diamond that is 7 points wide and 7 points high. Its
    left corner is (0, 0).

    ```
          x
        x x x
      x x x x x
    x x x x x x x
      x x x x x
        x x x
          x
    ```
    """)


@app.cell(hide_code=True)
def _(ic, solution):
    diamond = ic.Set("{ A[i,j] : -i <= j <= i and i - 6 <= j <= 6 - i }")
    solution(
        diamond.plot(),
        "The two edges at the left corner are `j = i` and `j = -i`. The two edges at "
        "the right corner (6,0) are `j = 6 - i` and `j = i - 6`. The points lie between them.",
    )


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Sparse sets

    A remainder can remove points at regular intervals. This set leaves out the
    points where `i + j` is a multiple of 3.
    """)


@app.cell
def _(ic, show):
    sparse = ic.Set("{ A[i,j] : 0 <= i,j < 8 and (i + j) % 3 != 0 }")
    show(sparse.plot())


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    `i % 3 = 0` means the same as `exists k : i = 3k`. Both describe the multiples of 3.
    """)


@app.cell
def _(ic, show):
    by_remainder = ic.Set("{ A[i] : i % 3 = 0 }")
    by_quantifier = ic.Set("{ A[i] : exists k : i = 3k }")
    show(by_remainder == by_quantifier)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    Only integer points count. The formula `1 <= 3i <= 2` holds for `i = 1/2`, but for
    no integer, so the set is empty.
    """)


@app.cell
def _(ic, show):
    show(ic.Set("{ A[i] : 1 <= 3i <= 2 }").is_empty())


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    **Exercise.** Define a chessboard pattern on the points `0 <= i,j < 8`. Each square
    of the board covers 2 × 2 points. The square that contains (0, 0) belongs to the set.
    """)


@app.cell(hide_code=True)
def _(ic, solution):
    board = ic.Set("{ A[i,j] : 0 <= i,j < 8 and (floor(i/2) + floor(j/2)) % 2 = 0 }")
    solution(
        board.plot(),
        "`floor(i/2)` numbers the columns of the board and `floor(j/2)` the rows. "
        "Neighbouring squares differ by one in one of the two numbers, so the remainder alternates.",
    )


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Set operations

    | Operation | Icosa |
    |:--|:--|
    | Union | `a \| b` |
    | Intersection | `a & b` |
    | Difference | `a - b` |
    | Is `a` a subset of `b`? | `a <= b` |
    | Equality | `a == b` |

    The union of a triangle and a square is one set with two parts.
    """)


@app.cell
def _(ic, show, triangle):
    square = ic.Set("{ A[i,j] : 4 < i < 8 and 0 < j < 4 }")
    show(triangle | square)
    return (square,)


@app.cell
def _(show, square, triangle):
    show((triangle | square).plot())


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    The difference removes points. Here it leaves the border of the window.
    """)


@app.cell
def _(ic, show, window):
    inner = ic.Set("{ A[i,j] : 0 < i,j < 7 }")
    show((window - inner).plot())


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    **Exercise.** Show in two ways that `triangle` and `square` have no point in common. Use
    a different operation each time.
    """)


@app.cell(hide_code=True)
def _(solution, square, triangle):
    by_intersection = (triangle & square).is_empty()
    by_difference = triangle - square == triangle
    solution(
        (by_intersection, by_difference),
        "The intersection is empty. Removing `square` from `triangle` also changes nothing.",
    )


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Spaces

    The name and the number of coordinates of a tuple form its **space**. Points in
    different spaces are different, even when their coordinates are equal.
    """)


@app.cell
def _(ic, show):
    show(ic.Set("{ A[i] : 0 <= i < 3 }") == ic.Set("{ B[i] : 0 <= i < 3 }"))


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    A set can contain several spaces, separated by `;`. One set can therefore describe
    several statements of a program, each with its own name.
    """)


@app.cell
def _(ic, show):
    both = ic.Set("{ A[i,j] : 0 < i,j and i + j < 6; B[i] : 0 <= i < 4 }")
    show(both.plot())


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Parameters

    List the parameters in front of the set. This set describes a triangle for every value
    of `N`.
    """)


@app.cell
def _(ic, show):
    symbolic = ic.Set("[N] -> { A[i,j] : 0 <= i <= j < N }")
    show(symbolic)
    return (symbolic,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    `bind` replaces parameters with numbers. `plot()`, `count()` and `points()` need a
    number for every parameter.
    """)


@app.cell
def _(show, symbolic):
    show(symbolic.bind({"N": 5}).plot())


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    The set operations work without numbers. Their answer holds for every value of `N`.

    **Exercise.** Is the triangle for `N` always contained in the triangle for `N + 1`?
    Is it ever equal to it? Predict both answers, then check them.
    """)


@app.cell(hide_code=True)
def _(ic, solution, symbolic):
    larger = ic.Set("[N] -> { A[i,j] : 0 <= i <= j < N + 1 }")
    solution(
        (symbolic <= larger, larger - symbolic),
        "It is always contained. The condition `N <= j < N + 1` means `j = N`, so the difference is one row. It is empty only "
        "when `N` is negative. The two sets are then equal, because both are empty.",
    )


@app.cell(hide_code=True)
def _(navigation):
    navigation(1)


if __name__ == "__main__":
    app.run()
