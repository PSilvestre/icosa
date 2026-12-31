# Limits and options

Pass limits to a request, objectives to a solver and code choices to a
lowering call. Sets, relations and schedules carry no settings.

## Work and time limits

A `Request` bounds one operation, including everything nested in it.

```rust
use icosa::{Request, Set, Values, runtime::Work};
use std::time::Duration;

fn main() -> icosa::Result<()> {
    let set: Set = "[N] -> { A[i,j] : 0 <= i <= j < N }".parse()?;
    let request = Request::new(Some(100_000), Some(Duration::from_secs(2)));
    let count = request.run(|| set.cardinality())?;
    println!("{} units, {} pivots", request.total(), request.count(Work::Pivot));
    assert_eq!(count.evaluate(&Values::from([("N".into(), 4.into())]))?, 10.into());
    Ok(())
}
```

- A request runs once. Create a new one to retry. Keep a clone to call
  `cancel()` from another thread.
- One unit is one event in [`Work`](../src/runtime.rs), such as a pivot, a
  branch node, a feasibility check or a block of parsed input. Time and
  memory per event vary, so add a timeout when elapsed time matters. It
  starts when you create the request, not when you run it.
- The charge for the same query does not depend on the number of workers.
- Work counts can change between releases. Measure tight limits again after
  an upgrade.
- Call `parse` inside the request if parsing should count.
- Threads you start yourself are outside the request.

For an optional query inside a larger request use
[`runtime::with_budget`](algebra.md#repeated-comparisons). It returns `None`
when only the local allowance ran out.

Some algorithms also have fixed internal limits. They return `Error::Limit`
with a reason other than `Limit::Work`. No limit ever turns into an answer.

## Error names

`Error::name()` returns one word per category. The command line and search
reports print the same words.

| Name | What it tells you |
|---|---|
| `violation`, `unordered` | A supplied schedule reverses a required pair, or leaves it in either order |
| `cycle` | The required pairs contradict each other, so no schedule exists. Only operations that enumerate the pairs report it: `linearize`, `Memory::schedule` and `Objectives::rank`. A solver reports `stalled` or `exhausted`. |
| `exhausted` | No clock of the searched family is legal |
| `stalled` | The affine search stopped without an answer |
| `limit`, `deadline`, `cancelled` | The question is undecided |
| `memory_budget` | No plan that was tried fits the storage budget of the program |
| `unbounded` | An integer range or optimum has no end |
| `unsupported` | Icosa has no method for this input |
| `invalid_input` | The input is malformed or lacks a parameter value |

`Error::Limit` holds a `Limit` that names the exhausted resource.

## Solver workspace

`Request::default().with_workspace_limit(64 << 20)` allows 64 MiB for the
dense tables of schedulers, counts and measurements. The default is 128 MiB.
Read `request.peak_workspace_bytes()` afterwards.
[`with_workspace_limit`](../src/runtime.rs) lists what the limit covers.
Measure process memory separately.

`Fusion::Auto` splits a problem that does not fit. `Fusion::Joint` reports
`Limit::Workspace` with the bytes requested and available. Neither
outcome proves that no schedule exists.

## Coming from ISL

The [ISL 0.28 manual](https://libisl.sourceforge.io/user.html) keeps options in
a context shared by a group of objects. Icosa passes them per call.

| ISL | Icosa |
|---|---|
| `max_operations`, reset, abort | `Request` with a limit, a timeout or `cancel` |
| `on_error`, last error | `Result` in Rust, exceptions in Python |
| `schedule_algorithm` | `Solver::Pluto`, `Feautrier`, `Shared` or `Auto` |
| `schedule_max_coefficient`, `schedule_max_constant_term`, `schedule_parametric` | `AffineOptions::max_coefficient`, `max_offset`, `parametric` |
| `schedule_outer_coincidence`, `schedule_maximize_coincidence` | `Goals::parallel` on named rules. Check with `is_parallel`. |
| `schedule_whole_component`, `schedule_serialize_sccs` | `Fusion::Joint`, `Auto` or `Separate` |
| `ast_build_group_coscheduled`, `ast_build_separation_bounds` | Not needed |
| Band options `atomic`, `separate`, `unroll` | [`Form::Whole`, `Separate`, `Flat`](loops.md#choose-a-form) for any selection of loops |
| Band option `isolate` | [`Shape::cut`](loops.md#cut-around-a-region), with several regions of any depth. `Schedule::whole` computes the full tiles. |
| Context of `isl_ast_build` | The `context` of [`Schedule::lower`](loops.md#facts-about-parameters). The generated code checks it. |
| `at_each_domain`, `isl_ast_build_access_from_pw_multi_aff` | [`Shape::index`](loops.md#give-calls-a-value) |
| `tile_scale_tile_loops`, `tile_shift_point_loops` | Tiles add floor-divided levels and keep the original points |
| `context`, `gbr`, `closure`, `convex`, `bound` | Internal. Icosa selects the algorithm and reports exactness. |

ISL combines proximity distances into one bound. Icosa can score each named
rule on its own. See [how tiers are scored](design.md#pluto-style-bands).
