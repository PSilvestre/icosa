# Counting

Icosa counts the integer points of a set, sums coordinates over them and
finds the largest count, exactly and for symbolic parameters. This page
explains which inputs are cheap, which are not, and how to check a result.
For the calls see [counts and bounds](algebra.md#counts-and-bounds).

## What to expect

| Input | Cost |
|---|---|
| Independent intervals and boxes | Constant per piece, for any size |
| One or two counted coordinates with congruences | Small, for any period |
| Coupled congruences on three or more coordinates | Reduced to independent coordinates first |
| Union where each point lies in a consecutive run of clauses | One subtraction per clause, when Icosa can prove the run |
| Projected unions with the same floor definitions | Count the union with those floors as extra coordinates. |
| Other overlapping unions | Work can grow exponentially with the number of overlapping clauses. |
| Projection with hidden coordinates | One representative per visible point. Cost grows with the coefficients and the number of hidden coordinates. |
| High dimension or many vertices | Cone decomposition. Work grows quickly with the dimension and the degree. |

The size of a bound rarely matters. Coefficients matter when three or more
coordinates are coupled, because they set the periods of the floors and the
depth of the cone decomposition. The degree of a moment and the number of
coordinates matter most.

Without a limit, a hard query can run for a very long time, so set a
[`Request`](configuration.md#work-and-time-limits) for inputs you do not
control. Request work includes the terms of the polynomials.

An error says whether the request ran out (`RequestWork`) or a fixed internal
limit was reached, such as `PresburgerExpansion`. Neither gives a partial count.

## How it works

1. **Remove duplicates.** A projected point can have many hidden witnesses.
   When all clauses define the same floors in the same order, each point has
   one extension. Icosa counts the union in that larger space and keeps each
   clause’s guards. When witnesses can differ, Icosa combines the projected
   supports by inclusion and exclusion. For each term it keeps one witness,
   such as the end of an interval or the lexicographically least witness in
   slack coordinates. If it finds no such description, a sum without
   parameters fixes the first visible coordinate at each of its values. With
   parameters it first writes every witness as a floor.
2. **Make clauses disjoint.** Subtract earlier clauses from later ones. If
   every point lies in a consecutive run of clauses, subtracting only the
   previous clause is enough. The proof of that run is a sufficient test, so
   some unions that qualify still take the general path.
3. **Simplify.** Substitute equalities, split coordinates that do not interact
   and reduce the lattice of coupled congruences. Independent sums multiply.
4. **Sum.** One coordinate at a time uses closed formulas. Floors that vary
   with it take one sum per residue class. If their period is long and no
   product holds two different ones, each floor becomes a second coordinate
   instead. This gives planar regions with two vertices for any period.
   Three or more coupled coordinates race this elimination against
   [signed cone decomposition](https://barvinok.sourceforge.io/barvinok.pdf#page=45),
   as in Barvinok. The first pays for periods, the second for vertices.

### Sums without parameters

A sum without parameters races up to four methods under growing allowances.
Total work stays within a constant factor of the cheapest one.

| Method | Applies to |
|---|---|
| Merge the intervals on each visible line | Counts with hidden coordinates and few lines |
| The steps above | Every set |
| [Finite generating functions](proofs/finite-projection.md), after [Barvinok and Woods](https://arxiv.org/abs/math/0211146) | One bounded clause without `!=` |
| Scan the visible coordinates | Every bounded set. The cost grows with its box. |

The generating functions have a polynomial bound for a fixed number of
coordinates. The bound does not cover symbolic parameters or unbounded inputs.

## Maxima

With one parameter, `maximum` finds every turning point of the polynomial on
each region, so its cost grows with the digits of the range. With several, it
compares the endpoints and the integer neighbours of stationary points of
quadratics. Other forms enumerate a parameter with fewer than 65,536 values, or
return `Unsupported`. Growth without a bound is an `Unbounded` error. A
parameter value outside every piece counts as zero.

## Examples with known answers

| Query | Answer |
|---|---:|
| Triples `0 ≤ i,j,k < 10¹²` with `i+j`, `j+k` and `k+i` divisible by 1,000,003 | 999,998³ |
| Integers up to 10¹² of the form `1009x + 1013y + 1019z` | 999,999,896,175 |
| Integers up to 10¹² of the form `1009x + 1013y + 1019z + 1021u + 1024v` | 999,999,964,608 |
| Union of `k` squares of side `N`, each shifted by one | `N² + (k−1)(2N−1)` |

See how to [measure counting time](benchmarks.md#counting). The
[tests](../tests/relations/counts.rs) check these and other families against
enumeration, closed forms and independent recurrences.
