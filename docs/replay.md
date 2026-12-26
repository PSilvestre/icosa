# Save and replay a solve

A saved solve is a JSON file with a problem, a solver and the request
limits. **Replay** solves it with the current Icosa build and checks the
schedule against the original rules. You can reproduce a failure without the
compiler that triggered it.

From the repository root, save a solve and replay it with the schedule visible.

```sh
just replay examples/pipeline.poly --solver shared --save target/solve.json
just replay target/solve.json --schedule-map
```

Use a new path for `--save`. Icosa writes the file before solving, so you
also get one for a solve that fails.

| Input | What replay uses |
|---|---|
| `.poly` | Domain and named rules. Pluto is the default [solver](scheduling.md#solver-names). `--tie-break "B A"` prefers `B` over `A` at a tie. |
| Saved solve | The saved solver, options, goals, tie order and limits. Flags cannot override them. |
| [Saved schedule](#save-a-schedule) | The stored levels, checked again without a search. Accepts only `--schedule-map` and `--bands`. |
| [Objective ranking](objectives.md) | A baseline and alternatives with a shared cost model. Prints a JSON ranking with checked schedule maps. With `call.improve`, prints one best assessment and the edits that led to it. |

For a `.poly` input, `--budget` bounds each search and `--limit` bounds the
combined request. `--workspace-limit 67108864` allows 64 MiB of
[dense solver workspace](configuration.md#solver-workspace) and reports
the peak reservation. A saved `auto` solve starts with Pluto on every
replay, even when Feautrier found the original schedule.

The report shows the outcome and the work counters. The outcome is `checked`
or an [error name](configuration.md#error-names). Two flags ask for more.

- `--schedule-map` prints the schedule map under `schedule_map`.
- `--bands` prints the first level of each band and one parallel flag per level.

Icosa computes both on request, inside the request. They add to the printed
work and count toward its limit.

A **timestamp** gives an instance’s position in the schedule. Compare its
coordinates from left to right. In the shared pipeline above, `F[2]` maps to
`[2, 0, 2]` and `B[0]` maps to `[2, 1, 0]`. The first coordinates tie.
The second puts `F[2]` first.

## Explain a search

```sh
just replay examples/pipeline.poly --bands --explain
just replay tests/data/affine_retry.poly --solver auto --bands --explain
```

The `explanation` JSON names the requested policy. Each attempt lists
its solver, strategy, outcome, charged work and the request's peak workspace
so far. An attempt can find a candidate before validation fails.
Check the overall outcome. In the retry example above,
`work` includes both searches and the bands. Counts can change
between releases. To test the boundary, replay the same call with
`--limit` set to the reported total, then one unit less.

With `--bands`, `--explain` includes a required pair for each serial level.
Without it no level is tested. A stalled attempt
can list remaining strict links without proving a cycle.
See [search diagnostics](scheduling.md#search-diagnostics).

## Check for a cycle

A stalled solve alone cannot prove a conflict. Use `--diagnose` to
look for a cycle and a parameter binding that makes every edge hold.
Add `--param N=4` to fix one parameter and let Icosa find the rest.
Use `--reduce` to save a standalone [cycle reproducer](scheduling.md#symbolic-cycle-analysis).

```sh
just replay tests/data/join_cycle.poly --diagnose --reduce target/cycle.json
just replay target/cycle.json --check-cycle 3
```

Both commands exit nonzero because the required order is cyclic.
`--check-cycle N` enumerates up to N instances and N edges at one
complete binding. `--limit` bounds the solve. Use `--diagnostic-budget N`
to bound the separate symbolic search with `--diagnose`. An `inconclusive`
result leaves the cycle question open. Both diagnostics leave the solve
and its counters unchanged.

## Save from Rust

```rust
use icosa::{Problem, Request, Solver, schedule::Case};

fn main() -> icosa::Result<()> {
    let problem: Problem = "domain={ A[]; B[] }\nread={ A[] -> B[] }".parse()?;
    let case = Case::new(problem, Solver::default(), &Request::new(Some(10_000), None));
    let saved = Case::from_json(&case.to_json()?)?;
    assert!(saved.solve()?.map()?.is_equal(&case.solve()?.map()?)?);

    let request = saved.request();
    request.run(|| saved.problem.solve(&saved.solver))?;
    assert!(request.total() <= 10_000);
    Ok(())
}
```

`Case::new` copies the work and workspace limits of the request. Deadlines,
cancellation and worker pools belong to the running process and are not
saved. A saved schedule passes the same check as a new one, and claimed band
flags are never stored. `Case::solve` starts a fresh request with the saved limits. To
inspect the counters, run the solve in `case.request()` as above.
See [saved solves in Python](../python/README.md#save-a-solve).

## Save a schedule

`schedule.to_json()?` writes the problem, the levels of every instance and
the notes on bands, marks and tie order. `Schedule::from_json(&text)?` checks
every rule again, so an edited file can never skip the check. A schedule from
a file has no `clock()`.

```rust
use icosa::{Problem, Schedule, Solver};

fn main() -> icosa::Result<()> {
    let problem: Problem = "domain={ A[]; B[] }\nread={ A[] -> B[] }".parse()?;
    let schedule = problem.solve(&Solver::default())?;
    let saved = Schedule::from_json(&schedule.to_json()?)?;
    assert!(saved.guarantees(&"{ A[] -> B[] }".parse()?)?);
    Ok(())
}
```

## The files

This is a complete saved solve.

```json
{
  "format": 1,
  "icosa": "0.23.0",
  "problem": {
    "domain": "{ A[]; B[] }",
    "rules": [{ "name": "read", "kind": "before", "pairs": "{ A[] -> B[] }" }]
  },
  "solver": {
    "shared": {
      "coefficients": [[1]],
      "max_offset": 4,
      "budget": 100000,
      "goals": { "tiers": [], "ties": [], "preferences": [] },
      "weights": []
    }
  },
  "limit": 10000,
  "workspace_limit": null
}
```

- Sets, relations, names and exact integers are text. The writer reads its own
  text back and returns an error if one of them would change its meaning.
- An unknown field, a missing field and a repeated name are errors. Reading
  scopes the rules to the domain again and checks every goal.
- `icosa` names the version that wrote the file. `format` counts the changes of
  the file layout. A release reads one format and names both numbers when they
  differ. Keep the `.poly` input for long-term storage.
- A schedule file has `format`, `icosa`, `problem`, `entries` and `notes`. Each entry
  holds a `map` to levels, the positions of its `unordered` levels and
  `branches`, and the start of its `tail`, the levels that only break ties.

Across builds, compare error names or compare schedule maps with
`Relation::is_equal`. For a finite binding, compare the plans of `instantiate`.
Different orders can satisfy the same rules. Compare work counts separately.

Run `just replay --help` for all options and see
[schedule quality](benchmarks.md#schedule-quality) to compare candidate orders.
