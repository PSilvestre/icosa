# Bit complexity of the bounded reference algorithm

**Scope.** Fix the input dimension `d`, including every lifted variable, and
the total moment order `k`. Let `L` count all input bits of one bounded
rational polytope, one integral affine map `T` and the moment axes. Clear
positive row denominators. Their products use at most the sum of their bit
lengths. The number of facets and the number of output rows may grow.

**Bound.** On an exact machine with sufficient storage and
work allowance, the [reference algorithm](../../src/polyhedron/projection.rs)
computes the indicator series of the distinct image of the lattice points
and its requested moment in `L^O_{d,k}(1)` bit operations, including output.
The empty product gives cardinality. The target for the series is
[Barvinok–Woods, Theorem 1.7](https://arxiv.org/pdf/math/0211146#page=5).

The argument starts at [projected_moment](../../src/polyhedron/mod.rs).
It assumes polynomial-cost integer arithmetic, gcd, and reduced rational
arithmetic in the operand lengths. It excludes parsing, unrestricted unions,
symbolic parameters, unbounded lifts and [fallback dispatch](../../src/solver/count.rs).
It gives no small exponent or practical runtime estimate.

## Coordinate changes and admission

Write `n` for the working dimension and `B` for the largest local entry
bit length, at least one. Each use of a fixed `n` below is justified by
the dimension recurrence at the end.

- [Matrix::hermite](../../src/matrix.rs) works by unimodular row operations.
  On this path it has at most a dimension-dependent number of rows, even
  when it has many columns. In a two-row Euclidean pass the absolute
  remainders halve at least every two divisions after the initial exchange.
  There are `O(B)` quotients of `O(B)` bits. Thus even the crude bound
  `O(B²)` bits suffices for both transformed rows, including the multiplier
  matrix. Only a fixed number of row pairs and reductions above pivots
  change entries. Columns without a new pivot only cost scans. Composing
  this fixed number of polynomial bounds gives polynomial work and bits.
- For a square basis `A`, write `H=UA`. If nonsingular, back substitution in
  `H X = det(H) U` is integral by the adjugate formula. Reducing the common
  gcd gives `X'=s A⁻¹` at the least positive scale. Thus `s | Δ` and
  `Δ | sⁿ` for `Δ=|det A|`, the latter by taking determinants of `X'`.
  The final entries have `O_n(B)` bits by minors. A zero diagonal product
  detects singularity. The empty determinant is one.
- For equalities `Ax=b`, use `H=UAᵀ`. Each pivot fixes one integral
  coordinate of `Hᵀz=b` by exact division. Dependent equations check the
  residual. Setting the free coordinates to zero gives a particular
  solution `x=Uᵀz`. Varying them adds the **full** integer kernel.
  Only pivot equations can grow the solution. This is
  `solution_lattice`. Neither operation uses `Matrix::smith`, which has no
  stated complexity bound.
- [Classification](../../src/polyhedron/bounded.rs) takes the cone
  `a·x+bt ≥ 0`, `t ≥ 0` of the `m` inequalities by double description.
  A ray with `t>0` exists exactly when there is a rational point. A line or
  a ray with `t=0` then recedes. Neither test speaks about integer points.
  Rows enter one at a time. Up to scale, `n` independent equations fix each
  intermediate line or ray. Each equation is a tight row or sets to zero a
  coordinate that still has a line. Hence there are `O_n((m+1)^n)` of them.
  Each is stored as a primitive vector of `O_n(B)` bits by minors. Adjacency
  compares every pair with every ray and row. No fixed cap on rays applies here.
- Restrict the original integer rows. Dividing by the variable gcd and
  flooring the constant preserves integer feasibility. Each restriction by
  opposite rows lowers dimension, so at most `n` substitutions compose with
  the map. Applying the transposed Hermite chart to its linear part leaves
  visible coordinates with an injective final embedding and a saturated
  hidden kernel. This preserves holes such as odd integers under doubling.

## Bounded series without a projection oracle

[FiniteSeries::points](../../src/polyhedron/finite/points.rs) examines at most
`choose(m,n)` bases after restriction. It uses no integer search or
extreme-ray cap. To see the tie rule, relax row `j` outward by
`ε^(j+1)` for a sufficiently small positive `ε`. For a basis `A`, the
slack perturbation at row `j` is its relaxation minus the row applied
to `A⁻¹` times the basis relaxations. At a nonbasis tie the first nonzero
earlier contribution decides the sign, or the row's own relaxation wins.
This is `strict`. A strict inequality on the integer slack numerator
requires a margin of one. No infinitesimals enter the arithmetic.

Every selected basis limits to a feasible original vertex. Conversely,
a generic objective uniquely exposing an original vertex keeps its optima
near that vertex as the perturbation vanishes. The simple perturbed bases
limiting there have normal cones inside the original normal cone, with
disjoint interiors. They cover its generic interior by the preceding
objective argument and hence its closure. This also handles an original
polytope of smaller affine dimension. Use the **original** vertex for
every cone in this subdivision. Its coordinate extrema over the selected
bases, rounded inward, enclose all integer points.

By [Brion's formula and dual subdivision](https://arxiv.org/pdf/math/0603308#page=6),
lower-dimensional dual boundaries polarize to cones containing lines and
contribute zero. For the signed split let the new normal have coordinates
`α` in the old basis, with at least one positive entry. For a generic point
with coordinates `x`, inspect the interval of `t ≥ 0` with `x−tα ≥ 0`.
A finite positive upper endpoint contributes the positive child dropping
its tight coordinate. A positive lower endpoint contributes a negative
child. Their signed sum is one exactly when the interval contains zero.
This proves the split away from discarded boundaries. At a unimodular
leaf the rounded coordinates `ceil(A v)` of the original vertex `v`
give the first lattice point in the ray basis `A⁻¹`.

### Size of the split tree

The [exact reduction loop](../../src/matrix.rs) uses nearest-integer size
reduction and Lovász parameter `3/4`. Each squared prefix volume is a
positive integer. Size reductions preserve all of them. A swap multiplies
one by less than `3/4` and preserves the rest. Their initial product has
`O_n(B)` bits, so there are `O_n(B)` swaps and loop iterations. Squared
Gram–Schmidt lengths are ratios of successive volumes squared. Every
size-reduced row has coefficients of magnitude at most one half on earlier
orthogonal rows. Stored row lengths therefore stay bounded by the initial
lengths or a dimension-dependent multiple of the largest initial prefix
volume. At fixed rank each recomputation and reduction uses a fixed number
of rational operations on these bounded rows. This gives polynomial bit
cost. The [LLL first-vector bound](https://www.math.ucdavis.edu/~deloera/MISC/LA-BIBLIO/trunk/Lovasz/LovaszLenstraLenstrafactor.pdf#page=3)
also follows by multiplying the successive length inequalities.

For the row lattice of `s A⁻¹` the determinant is `sⁿ/Δ`. Thus the first
reduced row has norm at most `Cₙ s Δ^(−1/n)`. Above a dimension-only index
threshold this is less than `s`, so its centered residue is nonzero.
Choosing the shortest nonzero centered row only improves the bound.
Replacing row `i` by the resulting normal multiplies the index by
`|weightᵢ|/s` before primitive reduction. Consequently each large child
index is at most `Cₙ Δ^(1−1/n)`. In the small tail the centered weights
still halve the index. Skipping reduction for `s ≤ 15` only occurs at
`Δ ≤ 15ⁿ`.

Depth is `O_n(1 + log(1 + log Δ))`, with branching at most `n`. The
tree has polynomial size in the input bits. Each new normal is a primitive
reduction of a combination with coefficients of magnitude at most one
half. Its entry lengths grow by at most `O_n(1)` bits per level. Internal
Hermite intermediates never become child normals.

## Exact series operations

[FiniteSeries](../../src/polyhedron/finite.rs) stores rational multiples of
`z^p / ∏(1−z^a)`. Let `b` bound the factor count per term.

**Substitution.** For the affine push, perturb each monomial by
`exp(t h·p)`, applying translation once to its image exponent. For `c`
collapsed rays the constant Laurent coefficient of the numerator over
their denominators is a polynomial `E(h·p)` of degree at most `c`.
`coefficients` obtains it by truncated division. For a surviving monomial
`Y` with step `s=h·a`, expand its reciprocal denominator as

```text
1/(1−Y exp(st)) = Σⱼ Yʲ (exp(st)−1)ʲ / (1−Y)^(j+1).
```

Each extra power takes a forward difference `E(x+s)−E(x)`, reducing
degree by one. Nondecreasing ray indices enumerate each combination once,
including repeated rays. Total extra powers are at most `c`, so the
factor count stays at most `b`. The complete series is finite and all
principal parts cancel. This is the exponential form of
[Barvinok–Woods substitution](https://arxiv.org/pdf/math/0211146#page=8).

**Moments.** In direction `h`, the degree-`k` exponential coefficient of
a monomial is `(h·p)^k/k!`. The `k` axis differences leave exactly the
requested coordinate product. At most `2^k` shifts occur. For each ray and
shift the dot product against `(1,q,…,q^(a−1)) + shift` in ambient dimension
`a` is a nonzero polynomial. A ray supported only in the first coordinate
stays nonorthogonal because shifts are nonnegative. Hence at most `a−1`
integer trials fail per ray per shift. Even a growing output dimension
gives polynomial-bit powers. Truncation through order `b+k` suffices.

**Matching.** Lex-positive rays from both operands admit one positive
integer grading by descending powers of a base exceeding every ray's
absolute coordinate sum. For each term pair,
[preimages](../../src/polyhedron/finite/product.rs) matches equal exponents
inside the intersection of the two support boxes. The grading bounds the
sum of all nonnegative ray coefficients on either side. Monotone coordinates
can tighten the box and a ray forced outward from a tight face has
coefficient zero. These prunings preserve multiplicities. A bounded series
in at most `b₁+b₂` variables followed by pushforward counts exactly the
pairs at each exponent. Clipping is valid since the full coefficientwise
product vanishes outside the box. Neither box volume nor lattice point
count controls the loop length.

**Small supports.** For lifts with two or more hidden coordinates, a leaf
may enumerate a conservative box of at most 4,096 projected keys. A key holds the visible coordinates and
every height exposed so far.
Fixing a key leaves an interval on the last coordinate. Intersect the
rounded endpoints from every row with the enclosing bounds. Each nonempty
interval contributes one monomial, regardless of length. When both operands
are explicit, lookup of equal exponents multiplies the same coefficients as
the matching construction. The fixed scan cap preserves the bit bound.

## Width selection

The original bounded lift has trivial homogeneous recession cone.
Rounding, injective preimages and extra chamber guards preserve that
property, even when a section becomes empty. Hidden normals therefore
positively span the hidden space. Any nonzero axis and its negative
admit dual bases, so the direction table cannot be empty.

Fix a nonempty real fiber `s(y)+Bᵀu ≥ 0` at an integer key, with `r ≥ 2`
hidden coordinates. Minimize width over nonzero integral covectors. A
full-dimensional fiber contains a ball, so width grows at least linearly
with the norm. Otherwise an integral affine-hull normal realizes width zero.

[Dual bases](https://arxiv.org/pdf/0801.4336#page=11) give nonnegative
multipliers `Bp=w=−Bq` for such a covector `w`. The upper
bound `(p+q)·s(y)` on its width is linear and nonnegative on the common
dual cone. Some pair is tight at a minimum-width direction by linear
programming duality. [scores](../../src/polyhedron/width.rs) uses unordered
distinct pairs. Exchanging a pair reverses the direction, and a single
invertible basis cannot certify both signs. At most `choose(m,r)²` pairs
occur.

**One pair.** Its common dual cone `C` is `Lw ≥ 0`, `−Hw ≥ 0` for the two
scaled inverses. `C` is pointed because `L` is invertible.
[directions](../../src/polyhedron/width.rs) takes its primitive extreme rays
`v₁,…,vₖ` by double description. For `k<2` they are the only primitive directions.
Otherwise let `g` be the sum of the rows of `L`, `b=Σ g·vᵢ` and

```text
K = C ∩ {1 ≤ g·w ≤ b}.
```

If `w∈C` and `g·w=0`, then `Lw=0` and `w=0`. So `g·w` is a positive integer at
every nonzero integral `w∈C`, and `K` is bounded and contains each `vᵢ`. Let
`ℓ` be any linear bound that is nonnegative on `C`. An integral `w∈C` outside
`K` is `Σλᵢvᵢ` with `λᵢ ≥ 0` and some `λᵢ>1`, so `ℓ(vᵢ) ≤ ℓ(w)`. Inside
`K` a vertex of the integer hull attains the least value. The hull vertices
thus minimize `ℓ` over all nonzero integral points of `C`, for every key at
once. Primitive reduction only decreases cost.

For `r=2` the search walks the hull of the nonzero integral points of `C`
directly. The part that can hold a minimum is a chain of primitive directions,
successive ones with determinant one. Each division skips one collinear run and more than halves
the determinant with the last ray, so there are `O(B)` runs.

**Size of the hull.** For `r ≥ 3`,
[lattice_hull_with](../../src/polyhedron/hull.rs) starts from the integral
vertices of `K` and grows an inner hull. For a facet that a fractional vertex
of `K` violates, a complete [integer search](integer-search.md) minimizes its
normal over `K`. A minimizer `y` beyond the facet becomes a generator. Every
earlier generator `x` satisfies the facet, including those of the same round.
Split the values of each integral row of `K` into zero and dyadic intervals.
If `x` and `y` shared all intervals, `2y−x` would lie in `K` with a smaller
objective, a contradiction. The `2r+2` rows take values of `O_r(B)` bits.
Hence at most `O_r((1+B)^(2r+2))` generators occur. In fixed dimension the
inner hulls have polynomially many facets and a proved facet is never tested
again. Each objective starts a fresh integer program, since the bound for one
search does not cover cuts that earlier objectives leave behind.

By duality some pair is tight at a minimum-width covector. The least score
over all pairs is therefore **exactly** the minimum width at each key.
A constant upper bound below one independently certifies at most one
height. The search first tests the coordinate axes against all pairs, at
most `r·choose(m,r)²` bounds. For `W` distinct scores, cross multiplication and strict tie margins
give at most `W(W−1)` comparisons. Dividing the key normal by its gcd and
flooring the adjusted offset preserves the inequality on integer keys.
Keeping the smallest offset per primitive normal and rejecting conflicting
opposites preserves every winning integer key. Thus the children are
disjoint on keys and each inherits at most `m+W−1` rows. The double
description that tests a child for emptiness has `O_n((m+W)^n)` rays in lifted
dimension `n`.

## Projection and total cost

A primitive row admits a unimodular completion by Hermite reduction.
The [traversal](../../src/polyhedron/projection.rs) exposes that height
and recurses once per chamber. A thin certificate gives at most one
integer height, even if the height varies on the real fiber. Otherwise
the selected height has the minimum width `W` of the fiber. A nonempty
lower-dimensional fiber has minimum width zero, so its height is constant.

For full-dimensional fibers the gap between consecutive attainable
heights is at most `r²`. Otherwise take a closed slab strictly inside
the gap of length `g>r²`. A copy of the fiber scaled by `g/W` fits in the
slab by convexity, translating along the segment between support points.
Its minimum width is `g`, which exceeds `r²`.
Normalize its [John ellipsoid](https://people.math.sc.edu/howard/notes/john.pdf#page=1)
to the unit ball. The body lies inside the concentric ball of radius
`r`, so the transformed dual lattice minimum exceeds `r/2`.
[Euclidean transference, Lemma 2.3](https://www.mit.edu/~vinodv/papers/NISZK.pdf#page=9)
puts the covering radius below one. This forces a lattice point in the
slab, a contradiction.

Each ordinary shift removes from the survivors all heights with that
predecessor in the **original** indicator. Exactly the minimum remains.
The solver performs all `r²` shifts, or none after a thin certificate.
The diagnostic replay can also stop once `Σ n(n−1)` over surviving multiplicities is zero. With one hidden coordinate, subtracting the shifted
intersection retains the first integer in each interval without a
matching product. With no visible coordinates, a nonzero bounded count
gives the single empty key.

Start with `b₀,b₁ ≤ d`. At rank `r ≥ 2`, at most `r²` products each add
at most `bᵣ₋₁` factors per term, giving `bᵣ ≤ (1+r²)bᵣ₋₁`. A diagnostic
square uses at most `2bᵣ` variables and never feeds back into the series.
All auxiliary dimensions are therefore bounded in terms of `d` alone.

Each kernel maps polynomial-size data to polynomial-size data. In particular,
a rational sum uses at most the sum of the input denominator bit lengths
for a common denominator, with logarithmic additional numerator bits for
the number of summands. Products of weights have bounded multiplication
depth between such sums. There are polynomially many chambers, a fixed
number of products per chamber and recursion depth at most `d`. Disjoint
addition adds list lengths. This closes the polynomial recurrence for
the reference path, including output size.

**Implementation limits.** This is a bit-complexity argument for the
algorithm above. Machine indices, allocation sizes and work counters are
finite. A deadline or exhausted budget can prevent an answer. The bound
does not extend to ordinary solver dispatch or to heuristic switches between
representations. See the [measurements](../counting.md#two-routes-for-projections)
for observed results.
