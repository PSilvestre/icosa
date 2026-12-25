# Changelog

Icosa is experimental. A 0.x minor release can break the API. Work counts can
change in any release, so measure tight limits again after an upgrade.

## Unreleased

This release breaks the Rust and Python interfaces. Schedules can differ from
those of 0.22.2, and some have more permutable bands.

### Breaking changes: crate layout

- The crate root exports `Set`, `Relation`, `Space`, `Point`, `Name`,
  `Values`, `Int`, `Affine`, `Builder`, `Expr`, `Problem`, `Rule`, `Goals`,
  `Solver`, `Schedule`, `Edit`, `Accesses`, `Request`, `Error` and `Result`.
  Import every other name from `algebra`, `schedule`, `optimization` or
  `runtime`.
- Storage, retention, timelines and ranking moved from `icosa::schedule` to
  the new crate `icosa-planning`, with the program `icosa-replay`.
- `LimitReason` is now `runtime::Limit`: `Work`, `Workspace`, `Allocation`,
  `Argument` for a limit that you passed, or `Cap` for a fixed cap. Only the
  text names the cap.
- `Error::Internal` reports faults of the library. They were `Error::Invalid`.
- `Error::Violation` holds one `OrderWitness`, with an `OrderFailure` reason.
- The feature `allocation-metrics` is gone. Build with
  `--cfg icosa_allocations`.

### Breaking changes: algebra and linear programs

- `Relation::relabel` replaces `Relation::rename`. `basic_views` with `BasicView::into_piece`
  replaces `basic_spaces` and `snapshot`. `Relation::hull`
  returns the bounds of each axis and whether their box adds no pair.
- `endpoints_covered`, `covered_image_disjoint`, `define_locals`,
  `Piecewise::new`, `Piecewise::then`, the dense `ConstraintMatrices` and
  `Closure::bound` are gone.
- `Polyhedron::minimize_integer` replaces `Simplex::maximize_integer`.
  `SimplexWorkspace` and the methods `project`, `intersection`,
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
- `Explanation::run` takes the request.
- Feautrier rejects a preference or alignment outside a tier. It ignored them.
- `Scan` names its level and says whether it is parallel.
- `RankingFile::run(&Request)` replaces `rank_json`, so a caller can limit or
  cancel it. `Objectives` takes a machine: `Serial`, `Timed` or symbolic.
  `rank` over a family replaces `best`.
- Saved solves and rankings need `"format": 1`. A comment such as
  `# tie_break = B A` in a `.poly` file has no effect.
- In `icosa-c`, `emit` takes `Options`.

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
- Subtraction and subset tests of large disjoint unions finish.
- C and Rust loops agree where a sum could overflow. C uses plain `for` loops
  and can mark parallel loops with OpenMP.
- `rank` compares the declared tiers before slot bytes.
- Python: Ctrl-C stops a running search. `Problem`, `Rule` and `Schedule` can
  be inspected, copied and pickled. Plots keep the coordinates of a shortened
  label.

### Performance

- Counting, maxima of counts and closures of several translations choose a
  cheap method on inputs that took seconds.
- Reading and printing short relations and building long `Expr` sums got
  slower.

## 0.22.2

Initial public release of Icosa for Rust and Python. It includes exact integer
relations, dependence analysis, checked scheduling, code generation, SVG
plots and an interactive [course](course/README.md).

### Solver improvements

- Pluto uses dependence order to plan its search, reducing the effect of
  statement names on pipeline scheduling.
- Dense flow analysis indexes repeated lookups by tuple space.
- Count overlapping regions with shared floor expressions more efficiently.
- Subtraction merges consecutive points even when some use equal lower and
  upper bounds and others use explicit equalities.
- Small difference graphs keep up to two outgoing edges per vertex inline.
