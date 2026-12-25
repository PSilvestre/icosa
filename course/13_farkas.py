import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import anywidget
    import icosa as ic
    import marimo as mo
    import traitlets

    from classroom import Lesson

    page = Lesson(13)
    return anywidget, ic, mo, page, traitlets


@app.cell
def _(page):
    page.intro(r"""
    A compiler wants to reorder a loop. How can it **find** an order that
    respects every read, even when it doesn't know the loop bounds yet?
    Farkas’ lemma turns that question into a few linear constraints the
    compiler can solve. Let's derive them for a small loop.

    ```python
    s = load()
    for x in range(7):
        for y in range(x + 1):
            out[x, y] = s + x + y
    ```

    Call the write to $s$ the **producer** $P$. Each loop iteration
    $C[x,y]$ is a **consumer** that reads $s$. We call the required order
    $P \to C[x,y]$ a **dependence**. There are 28 of them, one per integer
    point in the triangle $0 \le y \le x \le 6$.

    ## Which reads would run too early?

    A **schedule** assigns a logical timestamp to each operation. Smaller
    times run first. A timestamp can have several coordinates, compared
    from left to right like words in a dictionary. Start with the first one.

    Put the write at 0 and the reads at $6 + ax + by$. This is an **affine**
    rule, a constant plus a weighted sum of the loop indices. We fixed the
    time of $C[0,0]$ at 6 so that only two numbers remain for us to choose.
    Moving one step in $x$ changes the time by $a$. Moving one step in
    $y$ changes it by $b$.

    The **delay** $\Delta$ is the reader's time minus the writer's time.

    - **Reversal** ($\Delta < 0$). The read runs before the write, so it cannot get the value it needs.
    - **Tie** ($\Delta = 0$). This coordinate leaves the order undecided. A later coordinate must put the write first.
    - **Ordered** ($\Delta > 0$). The write already comes first.

    The dot on the left selects **one schedule** $(a,b)$. The right plot shows
    **all readers** $(x,y)$ under that choice. Crosses are reversals, rings
    are ties and filled dots are ordered. The dashed line marks zero delay
    when it cuts through the triangle.

    Try $(1,-3)$. The reader at $(6,6)$ gets time $6+6-18=-6$.
    Increase $b$ by one, then one again. What happens to that reader?
    In the notebook you can drag the dot or use the arrow keys.
    """)


@app.cell
def _(ic, mo):
    reads = ic.Relation("{ P[0] -> C[x,y] : 0 <= y <= x <= 6 }")
    mo.show_code()
    return (reads,)


@app.cell
def _(anywidget, mo, reads, traitlets):
    class _Diagram(anywidget.AnyWidget):
        _esm = mo.notebook_dir() / "public" / "farkas.js"
        coefficients = traitlets.List(traitlets.Int(), [1, -3]).tag(sync=True)
        points = traitlets.List().tag(sync=True)

    control = mo.ui.anywidget(_Diagram(points=[p for _, p in reads.range().points()]))
    mo.as_html(control)
    return (control,)


@app.cell
def _(control):
    a, b = control.value["coefficients"]
    weights = (1, 1 + a, 1 + a + b)
    return a, b, weights


@app.cell
def _(mo):
    mo.md(r"""
    ## Where does the shaded region come from?

    At $(1,-2)$ the last reversal becomes a tie. At $(1,-1)$ every delay
    is positive. We could try schedules one by one, but the compiler wants
    a rule describing **all** choices with no reversals.

    Choose $a,b$ so that $6+ax+by \ge 0$ for every $0\le y\le x\le 6$.

    Start with what the loop bounds already guarantee. The distance in $x$
    to the right edge is $6-x$, the gap between the indices is $x-y$,
    and the height above the bottom edge is $y$. All three are nonnegative.

    Suppose we can write the delay as

    $$6+ax+by = u(6-x) + v(x-y) + wy.$$

    If $u,v,w$ are nonnegative, every term on the right is nonnegative.
    Those three numbers are a **certificate**, a short proof that no
    point in the triangle can give a negative delay.

    How do we find the weights? Expand the right side to get
    $6u + (v-u)x + (w-v)y$. For the two formulas to agree everywhere,
    the constant and the coefficients of $x$ and $y$ must match.

    | Match | Equation | Weight |
    |:---|:---|:---|
    | Constant | $6u=6$ | $u=1$ |
    | $x$ | $v-u=a$ | $v=1+a$ |
    | $y$ | $w-v=b$ | $w=1+a+b$ |
    """)


@app.cell
def _(a, b, mo, weights):
    _u, _v, _w = weights
    _minimum = 6 * min(weights)
    _corner = [(0, 0), (6, 0), (6, 6)][weights.index(min(weights))]
    if _minimum < 0:
        _reason = (
            f"At **{_corner}** only the term with weight {min(weights)} contributes. "
            f"The read runs **{-_minimum} ticks early**."
        )
    elif _minimum == 0:
        _reason = (
            f"All weights are nonnegative. At **{_corner}** the delay is **zero**. "
            "A later time coordinate must break the tie."
        )
    else:
        _reason = (
            f"All weights are positive. The minimum delay is **{_minimum} ticks**, "
            f"attained at **{_corner}**."
        )
    mo.md(rf"""
    For the choice $(a,b)=({a},{b})$, the weights are $({_u},{_v},{_w})$.

    $$\Delta = \mathbf{{{_u}}}(6-x) + \mathbf{{({_v})}}(x-y) + \mathbf{{({_w})}}y$$

    {_reason}
    """)


@app.cell
def _(mo):
    mo.md(r"""
    Could a negative weight work if the other terms compensated for it?
    Look at the corners. At $(0,0)$ the delay is $6u$, at $(6,0)$ it is
    $6v$, and at $(6,6)$ it is $6w$. Each corner isolates one weight.
    A negative weight always exposes a reversal there.

    So the shaded region is **exactly** the intersection of two inequalities.

    $$a \ge -1 \qquad\text{and}\qquad a+b \ge -1.$$

    The vertical boundary comes from $(6,0)$ and the sloping boundary
    comes from $(6,6)$. Fixing $a=1$ gives $b\ge -2$. That explains why
    the point $(1,-2)$ lies on the boundary.

    ## What Farkas’ lemma adds

    We saw why a certificate is sufficient. The surprising part is that
    it is also necessary. Even when no corner isolates a single weight,
    **every valid affine inequality has a certificate**.

    A **polyhedron** is the set of points satisfying a finite list of
    linear inequalities. Write each inequality with zero on the right,
    as $g_i(z)\ge 0$. In our triangle $z=(x,y)$ and the three functions
    are $g_1=6-x$, $g_2=x-y$ and $g_3=y$.

    **Affine Farkas lemma.** Suppose these $m$ inequalities have rational
    coefficients and describe a nonempty polyhedron $D$. For any affine
    delay $\Delta$, the following statements are equivalent.

    1. **Every point passes.** $\Delta(z)\ge 0$ for every rational point $z$ in $D$.
    2. **A certificate exists.** We can choose nonnegative weights
       $\lambda_0,\ldots,\lambda_m$ that make the following identity hold for all $z$.

    $$\Delta(z)=\lambda_0+\sum_{i=1}^{m}\lambda_i g_i(z).$$

    Each $\lambda_i$ is a **Farkas multiplier**. It tells us how much of
    one known inequality to use. The extra constant $\lambda_0$ allows a
    positive offset. We could set it to zero in our example because
    $(6-x)+(x-y)+y=6$ already supplies the constant.

    ## How a polyhedral scheduler uses the lemma

    Now let the triangle grow to $0\le y\le x\le N$ and choose the delay
    $\Delta=N+ax+by$. The compiler cannot list every read for every $N$.
    But the same three weights work for **all** sizes at once.

    $$\Delta=(N-x)+(1+a)(x-y)+(1+a+b)y.$$

    The conditions $a\ge -1$ and $a+b\ge -1$ no longer mention $x$, $y$
    or $N$. The compiler can solve for $a,b$ before the program runs.

    In general, $z$ contains the writer's indices, the reader's indices
    and any size parameters. A polyhedral scheduler builds one time
    coordinate at a time.

    1. **Choose unknowns.** Give each statement an affine time formula
       with unknown coefficients. Subtract the writer's time from the
       reader's to get the delay for a pair.
    2. **Build constraints.** For each polyhedron of pairs still tied,
       require a nonnegative delay. Match coefficients as we did above.
       The indices disappear. Only linear constraints on schedule
       coefficients and multipliers remain, even for infinitely many pairs.
    3. **Solve and repeat.** Solve the constraints together so that each
       statement gets one consistent time formula. A Pluto-style scheduler
       can also prefer short delays. Pairs with positive delay are ordered.
       Keep the tied pairs for the next coordinate.

    The lemma supplies a feasibility test. The scheduler chooses among the
    feasible schedules. Icosa's Pluto solver can form equivalent constraints
    directly from the corners here, since the corners give exactly the three
    weight tests above.

    **Why rational points matter.** The proof covers even the space between
    integer dots. For $0 \le 2x \le 3$, the delay $1-x$ passes at both
    integer points, 0 and 1, but fails at $x=3/2$. A rational certificate
    would rule out that choice. Icosa checks candidate rows against the
    original integer pairs when fractional corners leave the test incomplete.
    """)


@app.cell
def _(mo):
    mo.md(r"""
    ## Check the schedule with Icosa

    A timestamp can have several coordinates. Compare them from left to
    right and stop at the first difference. For example, $(0,0)$ comes
    before $(0,1)$, but no second coordinate can put $(0,0)$ before $(-6,1)$.

    Here `reads` contains the required pairs $P\to C[x,y]$. The relation
    `before` contains pairs ordered by the first coordinate. Intersecting
    its reverse with `reads` finds the reversals. Removing both directions
    from `reads` leaves the ties.
    """)


@app.cell
def _(a, b, ic, mo, reads):
    clock = ic.Relation(f"{{ P[0] -> [0]; C[x,y] -> [6 + {a}*x + {b}*y] }}")
    before = clock.lex_less_than(clock)
    reversals = reads & before.reverse()
    ties = reads - before - reversals
    mo.show_code()
    return reversals, ties


@app.cell
def _(a, b, ic, mo, reads, reversals, ties):
    if reversals.is_empty():
        _sites = reads.domain() | reads.range()
        _schedule = ic.Relation(
            f"{{ P[0] -> [0,0,0,0]; C[x,y] -> [6 + {a}*x + {b}*y,1,x,y] }}"
        ).restrict(_sites)
        ic.Problem(_sites, reads).check(_schedule)
        _result = (
            "Icosa checked the complete schedule. The write gets $(0,0,0,0)$ "
            r"and each read gets $(\Delta,1,x,y)$. The 1 puts tied reads after "
            "the write. The last two coordinates give each read a unique time."
        )
    else:
        _result = (
            "No later coordinate can repair these reversals. "
            "Choose coefficients in the shaded region to check a complete schedule."
        )
    mo.md(f"""
    For $(a,b)=({a},{b})$ there are **{len(reversals.pairs())}** reversed
    pairs and **{len(ties.pairs())}** ties. {_result}
    """)


@app.cell
def _(page):
    page.read(r"""
    Review [how to compare timestamps](08_schedules.py) if a tie still looks
    like a failure. To see which coefficients a compiler actually chooses,
    [compare two schedulers](14_solvers.py).
    """)


@app.cell
def _(mo):
    answer = mo.ui.radio(
        ["A reversal", "A tie", "A strictly positive delay"],
        label="Set a = −1 and b = 0. What happens everywhere along x = 6?",
    )
    expected = "A tie"
    mo.as_html(answer)
    return answer, expected


@app.cell
def _(answer, expected, page):
    page.feedback(
        answer.value,
        expected,
        "The delay is 6 − x. All seven readers on that side tie with the write.",
        "With b = 0 the delay is independent of y. Substitute x = 6.",
    )


if __name__ == "__main__":
    app.run()
