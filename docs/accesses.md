# From memory accesses to a schedule

Start with the program **before** reordering. Supply the instance domain,
a schedule map and the locations each instance reads or writes. Icosa
derives the hard edges. If you already have them, use [named rules](scheduling.md)
directly. See the [Rust](../examples/range_max.rs)
and [Python](../python/tests/test_access.py) examples.

```rust
use icosa::{Accesses, Solver, schedule::{AffineOptions, Times}};

let domain = "{ W[]; R[] }".parse()?;
let original = "{ W[] -> [0]; R[] -> [1] }".parse()?;
let access = Accesses {
    must_writes: "{ W[] -> X[] }".parse()?,
    reads: "{ R[] -> X[] }".parse()?,
    ..Accesses::default()
};
let facts = access.analyze(&domain, &Times::from_maps([&original])?)?;
let schedule = facts.problem()?.solve(&Solver::Auto(AffineOptions::default()))?;
facts.check(&schedule)?;
let source = schedule.rust()?;
# Ok::<(), icosa::Error>(())
```

## What the caller supplies

- Map aliases to the same location. Declare incoming locations in `entry`
  and observable results in `exit`. A kill erases a value. A subsequent
  read needs a fresh definition.
- Reads precede mutations within an instance. For explicit access sites,
  give each event an owner in `sites` and an intra-instance time tuple in
  `phases`. Events must be finite at each parameter binding.
- `analyze` takes `Times` and compares only overlapping accesses. Equal
  times leave two instances unordered. Pass `schedule.times()` for a
  checked schedule, or [fork](storage-proofs.md#guaranteed-order) a clock to
  keep groups of statements unordered. `analyze_order` takes a complete
  strict partial order instead, including transitive pairs.

## What the checker preserves

`facts.flow()` keeps the location in each `writer → [reader → location]`
relation. Must means every legal serialization and optional-write choice.
May means some choice, including must. `projected()` gives both without the location.
Missing sources are tracked per read and location. Inspect `live_in()`,
`live_out()` and `ambiguous()` before calling `problem()`.

| Hard order | What could go wrong without it |
|---|---|
| RAW, write before read | A read sees an older value. |
| WAR, read before overwrite | The value disappears before its last read. |
| WAW, write before overwrite | The wrong definition reaches a reader or an output. |

Automatic scheduling rejects ambiguous conflicts, possible reads of
erased values and missing inputs. Supply a better original order or more
precise aliases to resolve ambiguity. Use `problem_with` to add explicit
`before` edges or soft `align` and `near` preferences. They correspond to
validity, a preference for coincidence and a preference for proximity.

## Which order is guaranteed?

A **schedule map** gives each instance a tuple called a timestamp. Compare
tuples lexicographically. A **schedule** keeps information that a serial
map loses. It gives each instance a list of levels. The first level where two
lists differ orders the instances, or leaves them unordered if the level
belongs to an unordered split. Instances with equal lists stay unordered.

Use `schedule.guarantees(&pairs)?` to ask about a required relation and
`schedule.times().ordered(&pairs, None)?` to keep just the guaranteed pairs.
`order(None)?` returns every ordered pair. `map()?` picks one serial execution.
It breaks ties by statement and then by coordinates. Consecutive
iterations in that execution may be independent. Check conflicting
effects before running them in parallel.

- [Edits](scheduling.md#edit-a-schedule) apply as one batch. Paths select children
  by index, starting at zero. Sibling filters must partition the active
  instances. One statement can occur in multiple branches.
- [Conditional validity](../tests/conditional.rs) groups adjacent edges by
  tag. When a band separates a condition, the corresponding still-pending
  validity edges must hold. The solver tries the original rules, then
  conservatively retries with adjacent edges required. Use the checked
  result's `edit` method to recheck guards. Search can stall on a feasible
  problem.
- `check` tests a schedule against the frozen hard edges. `check_reordering` allows deterministic live ranges to swap if the
  original sources, visible outputs and caller rules survive. With
  optional writes it retains all frozen hard edges. `check_layout`
  checks a serial map and reuse proof for direct, single-value writes.
  Keep storage disjoint from entry cells. Release only after the last
  read and retain all outputs through exit.
- Expansion requires a finite contraction and unchanged effects. Only
  read-only instances may repeat. Extension pins inserted work to a prefix
  and checks that original reads and outputs survive. Both are changes of a
  [`Bound`](scheduling.md#rewrite-groups) schedule and need direct instance accesses.
- [Private reductions](../tests/reductions.rs) need an operator, identity
  and permission to reassociate. Reordering operands needs a commutative
  monoid. Strict order is the default.

The [ISL adapter](../adapters/isl-tree) and [CUDA emitter](../backends/cuda)
are separate crates.
