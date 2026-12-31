# Changelog

Icosa is experimental. A 0.x minor release can break the API. Work counts can
change in any release, so measure tight limits again after an upgrade.

## Unreleased

This release breaks the lowering calls of the Rust and Python interfaces. The order of the
instances is unchanged.

### Control over generated loops

- A `Shape` cuts a schedule around regions, separates or keeps whole loops, unrolls them by a
  factor or completely, and marks them. It works for any level, region or mark.
  See [Generate loops](docs/loops.md).
- `Schedule::whole` returns the full tiles, also of skewed domains.
- `Shape::need` proves that a loop has a constant number of iterations or contains no test.
  If not, the error names parameters and indices where it fails.
- `Shape::index` gives each call a value, such as the slot of a ring buffer. In the copies of an
  aligned, unrolled loop it is a constant.
- `outline` moves marked loops into kernels and leaves launches in the host program.
- The facts about parameters can be any set. The generated code checks them first.
- `lower` accepts schedules with a level such as `i % 2`. It returned `Unsupported`.
- Loops no longer repeat a guard that their bounds imply. A loop of at most one iteration, such as
  that of the last tile, becomes a test.
- One relation can give several index values that depend on each other, such as
  `[i % 32, floor(i / 32) % 4]`.
- Ranges that join into one, such as those of shifted statements, give one loop without a union.
- Block-cyclic domains, such as `floor(i / 16) mod 8 = p`, give loops with a stride and no inner
  test.
- Relations with nested quotients, such as `floor(i / 4) mod 3`, have explicit pieces. They
  returned `Unsupported`.
- Python has `Shape`, `Loops`, `Form`, `Kernel`, `rust`, `outline` and `Schedule.whole`.

### Breaking changes: Rust

- `Schedule::lower(&context, &shape)` takes a set of facts and a `Shape` in place of `&known` and
  `split`. Pass `&Set::from(&known)` for fixed values and `&Set::universe()` for none.
  `Shape::default()` replaces `Split::Ordered`, and
  `Shape::default().form(Loops::all(), Form::Whole)` replaces `Split::Whole`.
- `LoopNode` has the new variants `Assume`, `Mark` and `Launch`. `Scan` has a field `count`, and
  `Call` has `indices`.
- `Edit::Mark` has a field `level`. Pass `None` for a mark that stays in front of its group.

### Breaking changes: Python

- `Schedule.loops`, `loop_tree` and `rust` take `context` in place of `known`, and `shape` in
  place of `split`.

### Breaking changes: C

- The generated function returns 3 if the parameters are outside the context.

## 0.24.0

This release breaks one Rust constructor. The Python interface only gains an
option.

### Plots

- `Set.plot(arrows={"flow": relation})` draws relations as arrows between the
  points of one space with one or two coordinates. In Rust, call
  `icosa_plot::arrows`. See [Plotting](docs/plotting.md).
- A plot of one grid is cropped to the grid.

### Breaking changes: Rust

- `Request::new(limit, timeout)` takes an `Option<Duration>` in place of the
  deadline, an `Option<Instant>`. Pass `Some(timeout)` where you passed
  `Some(Instant::now() + timeout)`. The timeout starts when you create the
  request. `timeout_ms` in Python is unchanged.

### Course

- Twelve notebooks replace the 76 lessons. Read them on the
  [website](https://pedrosilvestre.com/projects/icosa/guide/) or run
  `just course`. The earlier lessons are in the repository at `v0.23.0`.

## 0.23.0

This release breaks the Rust and Python interfaces. Schedules can differ from
those of 0.22.2, and some have more permutable bands.

### Piecewise functions

- Build a function from a single-valued relation in [Rust](docs/algebra.md#piecewise-functions)
  or [Python](python/README.md#evaluate-a-piecewise-function). Add, subtract,
  scale, restrict and compose functions. Min and max compare whole tuples
  in lexicographic order.
- Use `prepare` for repeated point queries. Icosa extracts explicit formulas
  where it can and evaluates the remaining cases through the exact relation.

### Breaking changes: crate layout

- The crate root exports `Set`, `Relation`, `Space`, `Point`, `Name`,
  `Values`, `Int`, `Affine`, `Builder`, `Expr`, `Problem`, `Rule`, `Goals`,
  `Solver`, `Schedule`, `Edit`, `Accesses`, `Request`, `Error` and `Result`.
  Import every other name from `algebra`, `schedule`, `optimization` or
  `runtime`.
- Storage, retention, timelines and ranking moved to the new crate
  `icosa-planning`. See [its changes](#breaking-changes-icosa-planning).
- `LimitReason` is now `runtime::Limit`: `Work`, `Workspace`, `Allocation`,
  `Argument` for a limit that you passed, or `Cap` for a fixed cap. Only the
  text names the cap.
- `Error` is `#[non_exhaustive]`, so a `match` needs a `_` arm.
- `Work::Caller` replaces `Work::MemoryEvent`. Its counter is named `caller`.
- `Error::Internal` reports faults of the library. They were `Error::Invalid`.
- `Error::Violation` holds one `OrderWitness`, with an `OrderFailure` reason and
  the rule, if one is known. `ClockChange::Violation` holds the same type.
- `Conflict::clocks` replaces `DependenceWitness::clock`.
- The feature `allocation-metrics` is gone. Build with
  `--cfg icosa_allocations`.

### Breaking changes: algebra and linear programs

- `Relation::rename` is gone. Split a relation with `by_space`, name each part
  with `relabel` and join them with `union_all`. `relabel` on a whole relation
  names every tuple.
- `basic_views` with `BasicView::into_piece` replaces `basic_spaces` and
  `basic_snapshot`.
- `Display` of sets, relations and rational sets writes the readable form that
  needed `{:#}`. Compare values, not text, with files of an older version.
- `Relation::hull` returns `algebra::Hull`.
- `Expr` does not implement `Serialize`.
- `closure` and `powers` return a cover, not an error, at a solver cap.
- `Matrix::hermite`, `smith` and `kernel` return a `Result`.
- `endpoints_covered`, `covered_image_disjoint`, `define_locals`,
  `Piecewise::new`, `Piecewise::then`, the dense `ConstraintMatrices` and
  `Closure::bound` are gone.
- `Polyhedron::minimize_integer` replaces `Simplex::maximize_integer`.
  `Simplex::lex_min`, `SimplexWorkspace` and the methods `project`, `intersection`,
  `from_generators` and `hull` of `Polyhedron` are gone.
- `Int` no longer reads `1_000`.
- The JSON form of an `Expr` writes a sum as `[["k", x]]` and lists the
  operands of a minimum or maximum.
- Expressions and predicates nest at most 128 levels. Sums have any length.
- Syntax errors start with the line and column, and name the rule.
- A workspace limit also covers clones, and merging pieces counts as work.
  Set `Closure` budgets again: they count another unit.

### Breaking changes: schedules

- `AffineOptions` replaces `Pluto` as the options of `Solver::Pluto`,
  `Solver::Feautrier` and `Solver::Auto`. `max_norm` and
  `maximize_band_depth` are gone.
- `SharedOptions::weights` replaces `Goals::weigh`.
- `Bound` holds a schedule and its access effects. Use `Bound::new`,
  `expand` and `extend` in place of `bind_effects`, `Rewrite::Expand` and
  `Rewrite::Extend`. `Schedule` has no effects.
- `Rewrite::Group` replaces `Rewrite::Legacy`.
- `CheckedPlan::rust` is gone. Print the steps of `plan()` as
  [`examples/pipeline.rs`](examples/pipeline.rs) does.
- `Problem` and `Case` do not implement `Serialize`. Use `Case::to_json`, or
  write `domain` and `rules` and rebuild with `Problem::new`.
- `Explanation::run` takes the request.
- A solve rejects a `near` or `align` goal that no tier lists, if there are tiers.
- `Scan` names its level and says whether it is parallel.
- Saved solves need `"format": 1`. A comment such as
  `# tie_break = B A` in a `.poly` file has no effect.
- In `icosa-c`, `emit` takes `Options`.
- In `icosa-isl-tree`, `import_staged` takes a `Bound`. With no intermediate
  domain it replaces `import_effectful`.

### Breaking changes: `icosa-planning`

Rust:

- `schedule::{memory, retention, timeline, objectives}` are modules of
  `icosa_planning`. `Transformation`, `Frontier` and `Choice` are in
  `objectives`.
- `live(depth)?.usage(pool)` replaces `Retention::usage(pool, depth)`.
- `Overrun`, `CapacityViolation` and `Measurement` replace
  `retention::Violation`, `objectives::Violation` and `Observation`.
- A cut is `Cut::Time`, `Cut::Ordinal` or `Cut::Tick`. `Focus::Peak` with a cut
  replaces `Focus::TimedPeak`.
- `Frontier::new(problem, storage, family, context)` replaces
  `Objectives::frontier`.
- `RankingFile::from_json(text)?.run(&request)` replaces `rank_json`, so a
  caller can limit or cancel it.
- `memory::Error::Budget` replaces `Error::MemoryBudget`. `Memory::measure`,
  `analyze` and `schedule` return `memory::Error`.
- `Objectives` has `context`, `machine`, `storage` and `tiers`. The machine
  holds `limit`, `costs`, `slots` and `resources`. `Layout` is gone.
- `rank` with one `Source::Family` and the tiers of `Tier::goals` replaces
  `best`. It keeps the best member of a family. A `memory_time` tier replaces
  its weight. An excess over the slot budget is a violation, not an error.
- `Assessment::worst(&metric)` and `Assessment::violations` replace `Measured`,
  `SlotUsage` and the slot fields of `SerialSummary`.

Ranking files need `"format": 1`, and:

- `limit` and `costs` are in `machine.serial`. A timed machine has `limit` and
  `resources` in `machine.timed`.
- `storage` replaces `layout.pools`, and `machine.serial.slots` replaces
  `layout.slots`. An output is `{"producer": .., "bytes": .., "reads": ..}`.
- `call.rank` with one `family` replaces `call.best`.
- In a report, `cut` is `{"time": ..}`, `{"ordinal": ..}` or `{"tick": ..}`.
  `candidates` holds one member of each family. The focus kind `peak` replaces
  `timed_peak`. The slot fields of `serial` are gone.

In `icosa-replay`, `--schedule-map` replaces `--timestamps`, and
`--tie-break 'B A'` replaces the comment `# tie_break = B A`.

### Breaking changes: Python

- Errors: `Limit` replaces `BudgetExceeded`, and `MemoryBudget` replaces
  `MemoryBudgetExceeded`. All errors derive from `icosa.Error`.
- Types: `PiecewisePolynomial`, `AxisBounds`, `ParametricVertex` and
  `LoopNode` replace `Polynomial`, `Bounds`, `Vertex` and `LoopNodeView`.
- `Schedule.map()`, `bands()` and `is_parallel(level)` replace
  `schedule_map`, `bands` and `parallel`. `bands()` returns `Band` objects.
- `Closure.is_exact` replaces `exact`. `to_json` and `from_json` replace
  `json` and `parse`.
- `Bound(schedule, effects)` replaces `bind_effects`, and
  `Solver.shared(weights=...)` replaces `Goals.weigh`.
- The default `budget` of `count`, `count_many`, `sum`, `histogram`,
  `cardinality`, `moment`, `weighted`, `integer_hull`, `above` and `maximum` is
  now unlimited. It was 1,048,576. Pass `budget=` or use a `Request` for inputs
  that you do not control.
- The default `budget` of `closure` and `powers` is 4,096 of a new unit.
- `Violation.reason` replaces `unordered`, and `rule` can be `None`.
  `Conflict.clocks` replaces `DependenceWitness.clock`.
- `Schedule.from_map` takes `map=`, not `schedule_map=`. `ScheduleGroup.bands`
  holds `Band` objects.
- `Rule` compares by value and has no hash.
- `Rewrite.group` replaces `Rewrite.legacy`. `Bound.expand` and `Bound.extend`
  replace `Rewrite.expand` and `Rewrite.extend`. `Schedule.has_effects`,
  `max_norm=` and `maximize_band_depth=` are gone.
- `Problem.explain` takes `request=`. Inside `Request.run` it raises
  `ValueError`.

### Fixes

- The default solver no longer stops at an internal cap, stalls on a goal
  tier or stalls on unrelated statements when another search has an answer.
  `budget` bounds the integer search.
- Long expressions no longer overflow the stack.
- Every name prints in a form that reads back as the same name.
- `(i,j << k,l)` and `not (i << j)` parse.
- A deadline or work limit stops lattice reduction, polynomial arithmetic and
  rankings. Results no longer depend on the number of workers.
- Subtraction and subset tests of large disjoint unions finish. One that splits
  into too many pieces returns `Limit::Cap`.
- A count that lacks workspace for one method tries the others.
- The count of an empty set with an unbounded axis is 0.
- C reports an overflow before the first call. It uses plain `for` loops where
  no sum can overflow, and can mark parallel loops with OpenMP.
- `rank` compares the declared tiers before slot bytes.
- Python: Ctrl-C on the main thread stops a running search, but not a set
  operator. `Problem`, `Rule` and `Schedule` can be inspected, copied and
  pickled. Plots keep the coordinates of a shortened label.

### Performance

- Matrix products skip zero coefficients. Integer row operations accumulate
  products with checked arithmetic and fall back to arbitrary precision.
- Counting, maxima of counts and closures of several translations choose a
  cheap method on inputs that took seconds.
- Reading short relations, repeated conditions in a `Builder`, ranking a clock
  family and large order checks in Python got slower.

## 0.22.2

Initial public release of Icosa for Rust and Python. It includes exact integer
relations, dependence analysis, checked scheduling, code generation, SVG
plots and an interactive [course](https://pedrosilvestre.com/projects/icosa/guide/).

### Solver improvements

- Pluto uses dependence order to plan its search, reducing the effect of
  statement names on pipeline scheduling.
- Dense flow analysis indexes repeated lookups by tuple space.
- Count overlapping regions with shared floor expressions more efficiently.
- Subtraction merges consecutive points even when some use equal lower and
  upper bounds and others use explicit equalities.
- Small difference graphs keep up to two outgoing edges per vertex inline.
