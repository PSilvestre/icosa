# ISL comparison and behavior checks

## Compare with ISL

✓ means the library offers the operation directly. ✗ means it needs another
library or application code. The comparison covers the Rust API and the
[ISL 0.28 C API](https://libisl.sourceforge.io/user.html). Supported inputs,
budgets and failure modes [can differ](#behavior-checks).

| Integer sets and relations | Icosa | ISL |
|:---|:---:|:---:|
| Project coordinates and compose relations with floor divisions | ✓ | ✓ |
| Find [lexicographic extrema](algebra.md) as functions of the input | ✓ | ✓ |
| Compute positive transitive closure with an exactness flag | ✓ | ✓ |
| Represent all positive powers of a relation with a symbolic exponent | ✓ | ✓ |
| Count points for fixed parameter values | ✓ | ✓ |
| Return a [symbolic count](../tests/relations/counts.rs) as a function of the parameters | ✓ | ✗ |

For a fixed positive exponent, Icosa has [`Relation::power(k)`](../src/algebra/closure.rs).
Icosa's [`powers`](algebra.md#reachability) and ISL's `isl_union_map_power` keep the exponent symbolic and can return an overapproximation. [Barvinok](https://barvinok.sourceforge.io/barvinok.pdf#page=5)
adds symbolic counting to ISL through `isl_set_card`.

| Scheduling and code generation | Icosa | ISL |
|:---|:---:|:---:|
| Schedule with validity and proximity constraints | ✓ | ✓ |
| [Tile a loop nest](scheduling.md#generate-rust-loops) | ✓ | ✓ |
| [Infer flow from memory accesses](accesses.md) | ✓ | ✓ |
| Edit structured schedules with unordered branches | ✓ | ✓ |
| Read and write ISL schedule trees | [Optional adapter, subset](../adapters/isl-tree) | ✓ |
| [Weight named proximity rules and rank them by priority](scheduling.md#rank-competing-schedules) | ✓ | ✗ |
| [Explain a conflict](scheduling.md#explain-an-order-or-change-a-placement) with named rules and witnesses | ✓ | ✗ |
| [Enforce a live-byte budget](memory.md#optimize-intervening-work-and-live-bytes) over a bounded parameter context | ✓ | ✗ |
| Emit C loop source | [Optional, checked 64-bit](../backends/c) | ✓ |
| Emit Rust loop source | ✓ | ✗ |

Both libraries can exchange schedules as [maps](scheduling.md#generate-rust-loops).
A map gives each instance a time. To preserve unordered groups in Icosa,
keep the [`Schedule`](scheduling.md#edit-a-schedule) and take its map last.

## Behavior checks

On the ISL 0.28 test corpus, all 1,033 input literals parsed to the same set.
All 240 generated extrema matched too. `just parity` repeats the literal
comparison.

These fixtures track individual semantics. They do not imply API or performance parity. The ISL observations below used system ISL 0.28 GMP. A fiber is the set of outputs for fixed parameters, input point and target tuple space.

| Query and fixture | Oracle | Result in Icosa |
|---|---|---|
| Fixed minimum of [the staircase](../tools/bench/run.py) | ISL and MLIR, coordinates 0, 3, 6, … | Same tuple. Rust returns one minimum per nonempty space. |
| Symbolic minimum of `{A[i]->B[0]:i<0; A[i]->B[j]:i>=0}` | `isl_map_lexmin` reports unbounded | [Both extrema](../tests/relations/parity.rs) report unbounded. An empty fiber evaluates to `None`. |
| Symbolic minimum of `{A[i]->B[0,j]:j>=0; A[i]->B[1,j]}` | Direct lexicographic comparison gives B[0,0]. ISL reports unbounded. | Intentional difference. The unbounded second coordinate of B[1,j] can never win. |
| Projection of `j=floor(i/1000003), j>=T` onto i | ISL projects to i ≥ 1000003T | Same bound. [Floor and residue tests](../tests/relations/main.rs) check positive and negative regions. |
| Difference of [−10,10] and the projection i = 2x | ISL keeps the odd integers | [All ten odd values](../tests/algebra/main.rs). To subtract a piece, Icosa first writes its existential variables as floors. That search has fixed limits and can return `Limit`. |
| Minimum j ≥ 0 with j mod 1000003 = 1 | ISL returns 1 for every input | [Symbolic projection](../tests/relations/parity.rs) substitutes the residue class before eliminating bounds. A residue that cannot go stays as a hidden variable and is never enumerated. |
| Simplify [0,5] ∪ {7} under [0,6] | `isl_set_gist` gives i ≤ 5 | [Same inside the context](../tests/relations/main.rs). Results outside it are unspecified. |
| Wrap and unwrap A[0] → B[0], C[0] → B[0] and A[] → B[0,0] | Round trip including identical flattened coordinates | [Tuple identity preserved](../tests/relations/parity.rs). [Nested tuple tests](../tests/relations/main.rs) exercise interchange and products. |
| Last writer when W[3] may replace W[2] on cell 0 | Enumerate both choices, keeping other cells unchanged | [Must and may match](../tests/relations/main.rs). For a transitive partial order, use [partial flow](../tests/schedule/api/partial.rs). |
| Transitive closure of A[i] → A[i+1] | `isl_map_transitive_closure` gives j > i and marks it exact | [Exact translation](../tests/relations/reachability.rs). Each intermediate edge must exist. |
| Support in direction (1,1) on x,y ≥ 0, 2x + y ≤ 2, x + 2y ≤ 2 | Enumeration gives 1. ISL's convex hull retains the fractional apex. | [Integer optimization gives 1](../tests/linear/integer_hull.rs). Rational support remains 4/3. The explicit integer hull cuts off the apex. |
| Sparse parametric loops and partial skewed tiles | Ordered trace from a checked finite plan | [Compiled Rust traces](../tests/loops.rs) match on the tested fibers. Emission selects checked i64 or i128 operations. |

## Integer schedule certificates

A rational vertex is useful for an integer proof when all its lifted coordinates are integral, including quotient variables. Every integral recession direction can be taken arbitrarily often from an integer base point. The coefficient solver keeps those generators and skips integer-empty pieces. When fractional vertices remain, it checks the candidate row on the original integer pairs. Each violating pair adds a necessary inequality and consumes another search attempt from the same budget.

The [regressions](../tests/linear/integer_hull.rs) cover validity, alignment, proximity and Feautrier carry. In the two-pair case, one witness allows slopes (1,1) and a shift of two. The second witness forces slopes (2,1) at minimum norm. The tests use exact integer feasibility over unbounded parameters and independent checks of the resulting schedules.

Run `just test` for the Rust fixtures and `just differential --seed 4321 --cases 512` for the seeded bounded integer comparison. The symbolic ISL examples above are direct library observations outside that seeded suite.
