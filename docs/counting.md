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

The size of the numbers rarely matters. The shape of the constraints does.
Some paths scan a short coordinate directly. Without a limit, a hard query
can run for a very long time, so set a [`Request`](configuration.md#work-and-time-limits)
for inputs you do not control.

An error says whether the request ran out (`RequestWork`) or a fixed internal
limit was reached, such as `CountingResidues`. Neither gives a partial count.

## How it works

1. **Simplify.** Substitute equalities, reduce the lattice of the congruences
   and split coordinates that do not interact. Independent sums multiply.
2. **Make clauses disjoint.** Subtract earlier clauses from later ones. If
   every point lies in a consecutive run of clauses, subtracting only the
   previous clause is enough. The proof of that run is a sufficient test, so
   some unions that qualify still take the general path.
3. **Remove duplicates.** A projected point can have many hidden witnesses.
   When all clauses define the same floors in the same order, each point has
   one extension. Icosa counts the union in that larger space and keeps each
   clause’s guards. When witnesses can differ, Icosa combines the projected
   supports by inclusion and exclusion. For each term it keeps one witness,
   such as the end of an interval or the lexicographically least witness in
   slack coordinates. If it finds no such description, a count without
   parameters scans the visible coordinates. With parameters it first writes
   every witness as a floor.
4. **Sum.** One coordinate at a time uses closed formulas. Floors that vary
   with it take one sum per residue class. If their period is long and no
   product holds two different ones, each floor becomes a second coordinate
   instead. This gives planar regions with two vertices for any period.
   Planar and coupled regions use
   [signed cone decomposition](https://barvinok.sourceforge.io/barvinok.pdf#page=45),
   as in Barvinok.

### Two routes for projections

For a fixed projection Icosa alternates two methods with growing allowances:
the selection above and [finite generating functions](proofs/finite-projection.md)
after [Barvinok and Woods](https://arxiv.org/abs/math/0211146). Total work stays
within a constant factor of the cheaper one. See the [projection trials](benchmarks.md#projection-trials)
to compare methods under a fixed work limit.

The second method has a polynomial bound for a fixed number of coordinates.
The bound covers that algorithm. It does not cover the choice between methods,
symbolic parameters or unbounded inputs.

## Maxima

`maximum` compares the endpoints and the integer neighbours of stationary
points on each region. Some coupled forms return `Unsupported`. A parameter
value outside every piece counts as zero.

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
