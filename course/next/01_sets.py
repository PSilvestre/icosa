import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import icosa as ic
    import marimo as mo

    from lesson import show, solution

    return ic, mo, show, solution


@app.cell
def _(mo):
    mo.md(r"""
    # 1. Presburger sets

    The polyhedral model describes a program with sets of integer points and
    relations between them. This notebook covers the sets.

    ## Affine expressions

    A **quasi-affine expression** is built from integer constants, parameters
    and variables with these operations.

    | Operation | Example |
    |---|---|
    | Addition and subtraction | `i + j - 1` |
    | Multiplication by a constant | `3i` |
    | Division by a positive constant, rounded down | `floor(i/2)` |
    | Remainder of a division by a positive constant | `i % 3` |

    A **parameter** is an unknown integer that stays fixed, such as the size `N` of an array.

    - Valid: `42`, `N - 1`, `3i + 4`, `floor((i + N)/2)`
    - Invalid: `i*j`, `N*i`, `5/N`, `i % j`

    Multiplying or dividing by a variable or a parameter is not allowed.
    This restriction is what makes every question in this notebook decidable.
    """)


@app.cell
def _(mo):
    mo.md(r"""
    ## Presburger formulas

    A **Presburger formula** combines comparisons of quasi-affine expressions.

    | Part | Notation |
    |---|---|
    | Comparisons | `<`, `<=`, `=`, `!=`, `>=`, `>` |
    | Boolean operations | `and`, `or`, `not`, `implies` |
    | Quantifiers | `exists k : i = 3k` |

    - Valid: `0 <= i and i < N`
    - Invalid: `i + 1`, because it is a number and not a condition
    """)


@app.cell
def _(mo):
    mo.md(r"""
    ## Sets

    A **Presburger set** contains the integer vectors that satisfy a formula $p$:

    $$S = \{\, \vec{v} \in \mathbb{Z}^n \mid p(\vec{v}) \,\}$$

    In Icosa, write the tuple before the colon and the formula after it.
    The tuple can have a name, here `A`.
    """)


@app.cell
def _(ic, show):
    triangle = ic.Set("{ A[i,j] : 0 < i < j < 8 }")
    show(triangle.plot())
    return (triangle,)


@app.cell
def _(mo):
    mo.md(r"""
    `points()` lists the elements of a finite set and `count()` returns how many there are.
    """)


@app.cell
def _(ic, show):
    small = ic.Set("{ A[i,j] : 0 < i < j < 4 }")
    show((small.count(), small.points()))


@app.cell
def _(mo):
    mo.md(r"""
    ### Sparse sets

    A remainder in the formula leaves regular gaps.
    """)


@app.cell
def _(ic, show):
    sparse = ic.Set("{ A[i,j] : 0 < i,j < 8 and (i + j) % 3 != 0 }")
    show(sparse.plot())


@app.cell
def _(mo):
    mo.md(r"""
    `i % 3 = 0` is short for `exists k : i = 3k`. Both describe the multiples of 3.
    """)


@app.cell
def _(ic, show):
    by_remainder = ic.Set("{ A[i] : i % 3 = 0 }")
    by_quantifier = ic.Set("{ A[i] : exists k : i = 3k }")
    show(by_remainder == by_quantifier)


@app.cell
def _(mo):
    mo.md(r"""
    ### Integer points only

    A formula can have rational solutions and no integer ones. The set is then empty.
    Below, $1 \le 3i \le 2$ holds for $i = 1/2$ but for no integer.
    """)


@app.cell
def _(ic, show):
    show(ic.Set("{ A[i] : 1 <= 3i <= 2 }").is_empty())


@app.cell
def _(mo):
    mo.md(r"""
    ## Exercises

    Define each set and plot it.

    **a)** An upward triangle with a base of 7 points and a height of 4.

    ```
          x
        x x x
      x x x x x
    x x x x x x x
    ```
    """)


@app.cell
def _(ic, solution):
    upward = ic.Set("{ A[i,j] : 0 <= j < 4 and j <= i < 7 - j }")
    solution(upward.plot())


@app.cell
def _(mo):
    mo.md(r"""
    **b)** A diamond with a width and height of 7 points.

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


@app.cell
def _(ic, solution):
    diamond = ic.Set("{ A[i,j] : -4 < j < 4 and j <= i < 7 - j and -j <= i < 7 + j }")
    solution(diamond.plot())


@app.cell
def _(mo):
    mo.md(r"""
    **c)** The black squares of an 8 × 8 chessboard. The square (0, 0) is black.
    """)


@app.cell
def _(ic, solution):
    black = ic.Set("{ A[i,j] : 0 <= i,j < 8 and (i + j) % 2 = 0 }")
    solution(black.plot())


@app.cell
def _(mo):
    mo.md(r"""
    ## Set operations

    | Operation | Icosa |
    |---|---|
    | Union | `a | b` |
    | Intersection | `a & b` |
    | Difference | `a - b` |
    | Subset | `a <= b` |
    | Equality | `a == b` |

    The results are exact, even when they are not convex, as in this union.
    """)


@app.cell
def _(ic, show, triangle):
    square = ic.Set("{ A[i,j] : 4 < i < 8 and 0 < j < 4 }")
    show((triangle | square).plot())
    return (square,)


@app.cell
def _(mo):
    mo.md(r"""
    **Exercise.** Check that `triangle` and `square` have no point in common.
    """)


@app.cell
def _(solution, square, triangle):
    solution((triangle & square).is_empty())


@app.cell
def _(mo):
    mo.md(r"""
    ## Spaces

    The name and the number of dimensions of a tuple form its **space**.
    Points in different spaces are different, even when their coordinates agree.
    """)


@app.cell
def _(ic, show):
    show(ic.Set("{ A[i] : 0 <= i < 3 }") == ic.Set("{ B[i] : 0 <= i < 3 }"))


@app.cell
def _(mo):
    mo.md(r"""
    One set can hold points from several spaces, separated by `;`.
    Programs use this to give each statement its own name.
    """)


@app.cell
def _(ic, show):
    both = ic.Set("{ A[i,j] : 0 < i,j and i + j < 6; B[i] : 0 <= i < 4 }")
    show(both.plot())


@app.cell
def _(mo):
    mo.md(r"""
    ## Parameters

    List the parameters in front of the set. The result describes one set for every value of `N`.
    """)


@app.cell
def _(ic, show):
    symbolic = ic.Set("[N] -> { A[i,j] : 0 <= i <= j < N }")
    show(symbolic.bind({"N": 5}).plot())
    return (symbolic,)


@app.cell
def _(mo):
    mo.md(r"""
    Set operations work for all values of the parameters at once.

    **Exercise.** Show that the triangle for `N` is always contained in the triangle for `N + 1`.
    """)


@app.cell
def _(ic, solution, symbolic):
    larger = ic.Set("[N] -> { A[i,j] : 0 <= i <= j < N + 1 }")
    solution(symbolic <= larger)


if __name__ == "__main__":
    app.run()
