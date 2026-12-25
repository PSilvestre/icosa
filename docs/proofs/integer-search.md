# Termination and correctness of integer search

**Scope.** [IntegerProgram](../../src/linear/integer.rs) over integral rows
`a·x+b ≥ 0`, exact arithmetic, no private cap. Equalities are solved once at
construction. All searches run on the remaining free coordinates. Pivots, cuts and nodes charge
the request. **Claim.** `point` returns an integer point or proves there is
none. `minimum` returns the least value of `c·x` with a witness, `Unbounded`
or `Empty`. Each ends unless the request limit, cancellation or a deadline
stops it. Branches advance in order, so answers and
charges are independent of threads.

**Relaxation.** The simplex ends because it falls back to Bland's rule.
Each query adds at most three Gomory cuts, valid for every integer point.
Later queries on the same program keep them. An
empty cut relaxation has no integer point, and an integral basic solution
satisfies every row.

## Bounded polyhedra

`bounded` assumes `P` bounded. Dividing a row by the gcd of its normal and
flooring the constant keeps all integer points. Opposite rows with negative
constant sum leave none. Pairs of opposite rows are equalities:
`solution_lattice` gives exactly their integer solutions `o+Bz` with `B`
injective (see [finite projection](finite-projection.md)), so substitution
keeps `P` bounded and lowers the dimension by the rank.

Over `(x,t)`, the points of `K = {a·x+bt ≥ 0, t ≥ 0}` with `t>0` are the
multiples of `(x,1)`, `x∈P`. For nonempty bounded `P` the rest is `{0}`. The
recession program below finds the rows vanishing on `K`: `t` vanishes iff
`P=∅`, otherwise the others are the implicit equalities. Stating them lowers
the dimension again. After that `P` is full-dimensional, so
`F(c)=max{c·(x−y) : x,y∈P}` is a norm.

Coordinates whose rounded LP range has one value are fixed together. Each
fixed coordinate is an equality that `P` does not imply, so the next call has
a smaller dimension. This settles the quotients of residue tests without a
reduction. Otherwise reduction starts from the coordinates in order of range,
and runs only when the narrowest has more than two values.

Basis reduction keeps `b₁…bₙ` unimodular. By LP duality,
`F_{i+1}(b_{i+1}) = min_λ F_i(b_{i+1}+λb_i)`, attained at the multiplier `α`
of `b_i·(x−y)=0`. The function of `λ` is convex, so the best integer is
`⌊α⌋` or `⌈α⌉`. An exchange multiplies `F_i(b_i)` by less than `3/4` and
leaves `F_j(b_j)`, `j<i`, unchanged. For a full-dimensional body Lovász and
Scarf (1992) bound the number of exchanges, so reduction ends. In a fixed
dimension they bound it by a polynomial in the bit length and the number of
slices by a constant. These bounds hold for one query on a fresh program, since
kept cuts add rows. The [finite projection](finite-projection.md#width-selection)
relies on them and builds a program for each objective.

Correctness of the branch needs no reduction. For any primitive `b`, every
integer point lies in exactly one slice `b·x=v`, `v` an integer between the
rounded LP extremes, a finite range because `P` is bounded. Each slice is an
equality with primitive normal, so the next call has a smaller dimension.
The rounded interior point is checked against all rows before it is
returned. The recursion has depth at most `2n+1` and finite fan-out.

## Recession cones

`search` maximizes `Σs_i` with `0 ≤ s_i ≤ min(1, a_i·d)`. `d=0` is feasible and
the sum is at most `m`. A multiple of a relative interior direction of
`C={a·d ≥ 0}` makes `a_i·d ≥ 1` for every row positive somewhere on `C`, so
at an optimum `s_i=1` exactly there and `a_i·d=0` on the rest, the rows `E`
that vanish on `C`. The numerators give an integral `d`.

Let `H=UEᵀ` and `x=Uᵀz`. Rows of `E` depend only on `z₁`, the first `r`
coordinates. Their polyhedron `Q` is bounded: for `δ≠0` in its cone,
`D=Uᵀ(δ,0)` plus a large multiple of `d` lies in `C ⊆ ker E`, so
`Hᵀ(δ,0)=0` and `δ=0`. An integer `x∈P` gives `z₁∈Q`. Conversely an integer
`z₁∈Q` gives `x₀=Uᵀ(z₁,0)` on the rows of `E`, and every other row grows by a
positive integer along `d`, so `x₀+td ∈ P` for `t = max ⌈−(a·x₀+b)/(a·d)⌉⁺`.

## Branching first

A fractional vertex is first given to [branch and bound](../../src/linear/branch.rs)
with an allowance of 256 pivots. A finished branching is a complete answer: every
integer point satisfies one of the two bounds of each split, and a point is accepted
only at an integral vertex better than the incumbent. With a zero objective any
point settles feasibility. Branching that runs out of pivots or pending nodes says
nothing, and the search above starts from the original rows. The allowance is a
constant, so termination and the bounds above are unchanged.

## Optimization and exclusions

With `g` the content of `c`, the cut relaxation bounds `c·x/g` below by `L`
and a witness gives `U`. Each probe asks for a point with
`L ≤ c·x/g ≤ ℓ < U`, galloping `ℓ` up from `L`, then halving. A point lowers
`U`, none raises `L` to `ℓ+1`, so `O(log(U−L))` complete probes end with
`L=U`. A relaxation unbounded below with an integer point is unbounded over
the integers, since the integer hull of a rational polyhedron has the same
recession cone (Meyer 1974). This is a verdict, never a limit.

[Program](../../src/solver/linear.rs) handles `e·x+c ≠ 0`. An optimum on a hyperplane splits the
points off it into `e·x+c ≥ 1` and `≤ −1`, each with one exclusion fewer, the
second required to improve on the first. A ray from a point off every
hyperplane meets each at most once, so an unbounded program stays unbounded
exactly when a point avoids all of them.
