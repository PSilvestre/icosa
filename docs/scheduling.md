# Scheduling

An order edge points from **earlier to later**. State the edges in a
`Problem` and solve it. `solve` returns a `Schedule` only after a check
of every required edge.

```rust
use icosa::{Problem, Relation, Solver};

fn main() -> icosa::Result<()> {
    let domain = "{ A[i] : 0 <= i < 4 }".parse()?;
    let dependencies = "{ A[i] -> A[i-1] }".parse()?;
    let problem = Problem::from_dependencies(domain, dependencies)?;
    let schedule = problem.solve(&Solver::default())?;
    let first_before_last: Relation = "{ A[3] -> A[0] }".parse()?;
    assert!(schedule.guarantees(&first_before_last)?);
    assert!(schedule.map()?.is_injective()?);
    Ok(())
}
```

The execution order is 3, 2, 1, 0. `Problem` clips both endpoints to the
domain, so the dependency from 0 to −1 drops out. If every read must have
a producer, check [coverage](algebra.md#queries-on-sets-and-relations)
before clipping.

You can also [name rules](#build-dependencies-without-text),
[choose a solver](#choose-a-solver), [explain a failure](#explain-an-order-or-change-a-placement)
or [generate loops](#generate-rust-loops). See the [Rust setup](../README.md#quick-start)
or [Python guide](../python/README.md#schedule-a-domain).

## One reader, four microbatches

Run `cargo run --locked --example pipeline` from the repository root.
The first four lines show the occupied steps. The gaps for `pair` and
`locality` follow.

```text
0  F[0]
1  F[1]
2  F[2] B[0]
3  F[3]
```

Here, two operations **share a step but still have an order**. The backward pass
`B[0]` reads a value saved by the forward pass `F[0]`. Let forward work run two
microbatches ahead. Place `B[0]` just after `F[2]` if possible, and hold back
`F[3]` until `B[0]` has finished reading.

```text
domain    = { F[m] : 0 <= m < 4; B[0] }
stream    = { F[m] -> F[m+1] : 0 <= m < 3 }
data      = { F[0] -> B[0] }
progress  = { F[j] -> B[0] : 0 <= j <= 2 }
retention = { B[0] -> F[3] }
pair      = { F[2] ~! B[0] }
locality  = { F[2] ~ B[0] }
```

The `->` rules require order, even within a step. The other two rules express
independent preferences. `~!` requests the same outer step and `~` prefers a
short distance. Brackets below group the operations in each step.

```text
[F0] [F1] [F2 B0] [F3]    legal, aligned
[F0] [F1] [F2] [B0] [F3]  legal, one step apart
[F0] [F1] [F2] [F3 B0]    violates retention at B[0] -> F[3]
```

For code that runs these steps, [generate loops](#generate-rust-loops).

## Build dependencies without text

```rust
use icosa::{Expr, Problem, Rule, Solver, algebra::{set, tuple}};

fn main() -> icosa::Result<()> {
    let n = Expr::param("N");
    let i = Expr::var("i");
    let domain = set([tuple("A", [&i])], [i.ge(0), i.lt(n)])?;
    let next = tuple("A", [&i]).to(tuple("A", [&i + 1]), [])?;
    let problem = Problem::new(domain, [Rule::before("next", next)])?;
    let schedule = problem.solve(&Solver::default())?;
    assert!(!schedule.is_parallel(0)?);
    Ok(())
}
```

```python
from icosa import Problem, Rule, Space, param, var

N = param("N")
i = var("i")
A = Space("A")
domain = A[i].where(0 <= i, i < N)
successor = A[i].to(A[i + 1])
problem = Problem(domain, [Rule.before("next", successor)])
```

Coordinates bind across both endpoints. Parameters stay free.
`Problem` clips both ends to the domain, so the last iteration has no
successor. Use `image` to find the outputs reached from a set and
`preimage` to find the inputs that reach it. See the [Python guide](../python/README.md#build-sets-and-relations)
for shared predicates, stencils and named rules. Use `Builder::exists`
for extra local variables and `Relation::union_all(&pieces)` for batch
construction.

The native `Problem` reader accepts the same example in three lines.
With a shared `params` header, omit the braces on subsequent lines.

```text
params = [N]
domain = A[i] : 0 <= i < N
next = A[i] -> A[i+1]
```

## Choose a solver

`problem.solve(&solver)?` runs one `Solver`. `Solver::default()` is Pluto with
default options. Every solver returns the same `Schedule` type.

| Solver | What it searches for |
|---|---|
| `Solver::Pluto(options)` | Affine rows for each statement |
| `Solver::Feautrier(options)` | Affine rows that first maximize the number of whole dependence pieces carried |
| `Solver::Auto(options)` | Pluto, then Feautrier if Pluto finds nothing |
| `Solver::Shared(options)` | One time formula for all statements, with an offset each. Use it to prove that no such clock is legal, or which one is best. |

This example keeps the chain fixed and asks to place `B[]` close to `A[3]`.

```rust
use icosa::{Goals, Problem, Solver, Values, schedule::AffineOptions};

fn main() -> icosa::Result<()> {
    let domain = "{ A[i] : 0 <= i < 4; B[] }".parse()?;
    let edges = "{ A[i] -> A[i+1] }".parse()?;
    let problem = Problem::from_dependencies(domain, edges)?;
    let goals = Goals::new().near("{ A[3] -> B[] }".parse()?).tie_break(["A", "B"]);
    let options = AffineOptions { goals, ..Default::default() };
    let schedule = problem.solve(&Solver::Pluto(options))?;
    assert!(schedule.guarantees(&"{ A[0] -> A[3] }".parse()?)?);
    assert!(!schedule.bands()?.is_empty());
    schedule.instantiate(&Values::new(), 10)?;
    Ok(())
}
```

A `Schedule` keeps its problem. It gives every instance a list of **levels**.
The first level where two lists differ orders the two instances. Later queries
need no further input.

| Query | Answer |
|---|---|
| `guarantees(&pairs)?` | Whether every pair runs in order in each allowed execution |
| `order(None)?` | All ordered pairs. Pairs that may run in any order do not occur. |
| `map()?` | One serial execution as an injective map from instances to timestamps |
| `is_parallel(level)?` | Whether no required pair advances on this level after a tie on the earlier ones |
| `bands()?` | Groups of levels with proved `permutable` and `coincident` flags |
| `rows()` | The levels as affine rows, or `None` if one is a branch, a floor or unordered |
| `clock()` | The shared clock, or `None` for other solvers and after an edit |
| `instantiate(&parameters, limit)?` | A finite plan, checked again |

Supply all dependencies the application needs. Clipping both endpoints
cannot establish coverage of every read.

### Solver names

Every interface that selects a solver by name uses the same spellings.
`Solver::named` returns the solver with its default options.

| Name | Rust | Options |
|---|---|---|
| `pluto` | `Solver::Pluto` | `AffineOptions` |
| `feautrier` | `Solver::Feautrier` | `AffineOptions` |
| `auto` | `Solver::Auto` | `AffineOptions` |
| `shared` | `Solver::Shared` | `SharedOptions` |
| `family` | `objectives::Source::Family` | `SharedOptions`. For [objective candidates](objectives.md#candidates-and-limits) only. |

The first four work with `--solver`, in Python, in [saved solves](replay.md)
and as objective candidates. `shared` returns one clock. `family` ranks
every legal clock of the same shared family. Affine options on a shared
solver, shared options on an affine solver and unknown names are invalid
input.

## Retry a stalled affine search

Choose `auto` to try Feautrier when Pluto stalls or meets a limit of its own, such as
`budget`. A limit of the request, an interruption or invalid input stops the call. If
Feautrier then stalls, the call returns the error of Pluto.

| Caller | Opt in |
|---|---|
| Rust | `problem.solve(&Solver::Auto(AffineOptions::default()))?` |
| Python | `problem.solve("auto")` |
| CLI | `just replay tests/data/affine_retry.poly --solver auto --bands --explain` |

Both searches use the same tiers, tie order and affine options. Without tiers
the Feautrier retry scores no soft rule, so it ignores `align` and `near`.
`Solver::Feautrier` itself rejects `Goals::near` and `Goals::align` without tiers. Each search has its own budget. Use a [request](#limit-one-request) to limit the
combined work, including later queries. A [saved solve](replay.md)
starts with Pluto even when Feautrier found the schedule.

## Inspect a shared clock

The next three examples load [pipeline.poly](../examples/pipeline.poly).
If you use your own project, copy that file into its `examples/` directory.

```rust
use icosa::{Problem, Solver, Values, schedule::SharedOptions};

fn main() -> icosa::Result<()> {
    let input = include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/examples/pipeline.poly"));
    let problem: Problem = input.parse()?;
    let weights = vec![("locality".into(), 0, 3)];
    let schedule =
        problem.solve(&Solver::Shared(SharedOptions { weights, ..Default::default() }))?;
    assert!(schedule.guarantees(&"{ B[0] -> F[3] }".parse()?)?);
    let checked = schedule.instantiate(&Values::new(), 100)?;
    assert_eq!(checked.observations()[&"pair".into()].gap, 0);
    Ok(())
}
```

The outer tick is a shared dot product plus a statement offset.
Statement rank and lexicographic coordinates break ties. The default uses
the first coordinate and offsets 0 through 4. A `Clock` supplied to
`check_clock` must satisfy the required rules for all parameter values.

Each `(name, priority, weight)` in `SharedOptions::weights` reprices one named
preference. Lower priorities run first and a zero weight disables the rule.
By default missed alignment costs one at priority 0 and proximity
costs the largest absolute tick gap at priority 1. The finite plan reports
gaps in **occupied steps**, with a witness for each nonempty preference.

Use `Problem::check_plan` to verify ordered or unordered steps independently.
`linearize` finds a legal serialization or a named cycle on a finite input.
The limit applies to both the instance count and the total pair count.

## Rank competing schedules

To compare complete clocks under memory and resource constraints, use
[scheduling objectives](objectives.md). For guidance during synthesis,
use `Goals`.

In the pipeline, prioritize keeping the pair together, then minimize
the locality gap. Assign competing rules to the same tier to trade them
off by weight.

```rust
use icosa::{Goals, Problem, Solver, schedule::{AffineOptions, SharedOptions}};

fn main() -> icosa::Result<()> {
    let input = include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/examples/pipeline.poly"));
    let problem: Problem = input.parse()?;
    let goals = Goals::new().tier([("pair", 1)]).tier([("locality", 1)]);
    let options =
        AffineOptions { goals: goals.clone(), max_coefficient: Some(8), ..Default::default() };
    problem.solve(&Solver::Shared(SharedOptions { goals, ..Default::default() }))?;
    problem.solve(&Solver::Pluto(options.clone()))?;
    problem.solve(&Solver::Feautrier(options))?;
    Ok(())
}
```

Explicit tiers score only the listed objectives. They have to list the goals of
`Goals::near` and `Goals::align`. Required order always holds.
Give each name a positive weight and use it once. Empty `Goals` keeps each
solver’s defaults: Pluto and shared clocks score every soft rule, and Feautrier
scores none. A shared clock takes either `weights` or tiers.

Affine solvers score one row at a time. The available directions and
objective model depend on problem size and fusion settings. See
[objective semantics](design.md#pluto-style-bands) and the
[options](configuration.md#coming-from-isl).

## Shape the schedule

```rust
use icosa::{Goals, Problem, Solver, schedule::AffineOptions};

fn main() -> icosa::Result<()> {
    let input = include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/examples/pipeline.poly"));
    let problem: Problem = input.parse()?;
    let goals = Goals::new()
        .parallel([("data", 1)])
        .lifetime([("retention", 2)])
        .tie_break(["F", "B"]);
    let options = AffineOptions { goals, ..Default::default() };
    let schedule = problem.solve(&Solver::Pluto(options))?;
    println!("Outer row parallel? {}", schedule.is_parallel(0)?);
    Ok(())
}
```

Each call to `parallel` or `lifetime` adds a tier over **required** rules.
The former prefers zero distance. The latter minimizes the longest gap from
the first event to the second. Supply producer-to-release edges for retention.
This estimates duration in clock coordinates and does not model live bytes.
`tie_break` prefers ready statements at the same timestamp. Every dependency
still applies.

`AffineOptions::fusion` controls which statements share a loop. `Fusion::Auto`
adapts to problem size, `Joint` requests a dense model and `Separate`
orders dependent components separately. If no search meets the preferences,
`Auto` and `Separate` solve the required orders alone and then fit the
preferences to those rows. The fit moves only offsets and makes every row a band
of its own. It can therefore lose a tileable band of the first solve. To keep one,
drop the preferences that conflict with it. `budget` counts branches and trials over all
attempts. On small problems with default
goals, Pluto can separate two phases when every producer iteration must
finish before any consumer starts. Each phase can then run in parallel.
A pointwise dependence alone still allows fusion. This choice is independent
of the [solver retry](#retry-a-stalled-affine-search).

`is_parallel(i)` proves that no required pair equal on earlier rows advances
on row i. Use `schedule.carried_dependence(i)?` for one
such pair, its rule and parameter values, or `None` if the row is parallel.
The caller supplies all required dependencies.

## Explain an order or change a placement

A missing order in one proposed schedule does not prove a cycle.
Ask for a witness against that schedule, or check the original rules
for a [cycle](replay.md#check-for-a-cycle).

| Rust error | What it establishes |
|---|---|
| `Violation` | A supplied order fails a required pair. Inspect the pair and its `reason`. |
| `Stalled` | The affine search could not extend its chosen schedule. |
| `Exhausted` | The selected clock family contains no legal schedule. |
| `Limit` | An allowance ran out. Feasibility remains open. |
| `Cycle` | A concrete cycle contradicts the required order. |

```rust
use icosa::{Problem, Values, schedule::ConflictKind};

fn main() -> icosa::Result<()> {
    let problem: Problem = "domain = { A[]; B[] }
        forward = { A[] -> B[] }
        back = { B[] -> A[] }".parse()?;
    let conflict = problem.diagnose_cycle(&Values::new(), 16)?.expect("two-edge cycle");
    assert_eq!(conflict.kind(), ConflictKind::Cycle);
    for edge in conflict.witnesses() {
        println!("{} requires {} before {}", edge.rule, edge.before, edge.after);
    }
    Ok(())
}
```

`diagnose_cycle` enumerates a finite domain at a complete binding.
For partial bindings or symbolic domains, use
[`analyze_cycle`](#symbolic-cycle-analysis).

To [replay a failure](replay.md#check-for-a-cycle) from a checkout, run
`just replay tests/data/join_cycle.poly --diagnose`. The command exits
with an error and reports the cycle. Use `--reduce` to save a smaller input.

For shared clocks, `problem.diagnose(&options, &parameters, limit)?` returns
`None` if the family admits a schedule. Otherwise it checks the supplied
binding for a cycle before explaining why the family is exhausted. Call
`diagnose_cycle` or `diagnose_family` for just one check. Inspect `rules()`
and `witnesses()` on a conflict, or export it with `dot()` or `sre()`.

For repeated edits, keep a `SharedCache::default()` and call
`problem.shared_clock_cached(&options, &mut cache)`. It reuses matching distance projections
and checks each result against the current rules. Write each proximity once.
Its distance already includes both directions. Separate names contribute
separate weights.

To keep an equally good clock after an edit, take `clock` from
`previous.clock()` and use
`let (schedule, reason) = problem.reschedule(&options, &clock)?;`.
It scores the old clock under the new objectives and checks the current rules.
`ClockChange` distinguishes a better score, an explicit tie order, an excluded
clock and a concrete violation. Run `cargo run --locked -p icosa-planning --example sensitivity` to
inspect the effects of small edits on fresh and cached solves.

### Search diagnostics

```rust
use icosa::schedule::explain::Explanation;
use icosa::{Problem, Request, Solver};

let p: Problem = "domain={S[i]:0<=i<=5}\nprev={S[i]->S[i-1]}".parse()?;
let request = Request::default();
let (result, report) = Explanation::run(&request, || {
    let schedule = p.solve(&Solver::default())?;
    schedule.is_parallel(0)?;
    Ok(schedule)
});
let schedule = result?;
assert_eq!(report.carried[0].witness.rule, "prev".into());
# Ok::<(), icosa::Error>(())
```

Wrap one solve. The report's `solver`
names the requested policy. Each attempt's `solver` names the concrete
algorithm. With `Solver::Auto`, a failure of Pluto ends the current phase
and starts Feautrier from the original scoped rules. The report observes
the actual search, including retries. An attempt can produce a candidate
before the original rules have been checked. The outer result includes
the check and any later query. `carried` holds one required pair for each
level that `is_parallel` found serial inside the call.

Work is the change during each phase, including preliminary heuristics and
visits to sibling components. Peak bytes are the request high-water mark at
that point. The strategy names the main route through a phase.

| Strategy | Route |
|---|---|
| `directions` | Try fixed slopes |
| `model` | Search the coefficients |
| `scalar` | Order statements before their loops |
| `clocks` | Try the listed slopes of a shared clock |

A stalled component lists strict links still under consideration, with
original statement names. Its row count is local to that component.
These links can include unrelated or infeasible edges. To check for an instance cycle
at one binding, call `problem.diagnose_cycle(&params, limit)`
separately. A missing cycle leaves affine feasibility open.

### Symbolic cycle analysis

```rust
use icosa::schedule::CycleAnalysis;
use icosa::{Problem, Request, Solver, Values, schedule::Case};

let p: Problem = "domain=[N]->{A[]}\nback=[N]->{A[]->A[]:N=1}".parse()?;
let result = p.analyze_cycle(&Values::new(), CycleAnalysis::DEFAULT_BUDGET)?;
let CycleAnalysis::Cycle(proof) = result else { panic!("missing self edge") };
assert_eq!(proof.witnesses()[0].parameters[&"N".into()], 1.into());
let case = Case::new(proof.problem()?, Solver::default(), &Request::default());
let json = case.to_json()?;
# Ok::<(), icosa::Error>(())
```

`Problem::analyze_cycle` fixes any supplied parameters. It ignores
preferences and searches the scoped strict rules for either proof.

| Result | Meaning |
|---|---|
| `Cycle` | One binding and a checked closed walk disprove feasibility. |
| `Acyclic` | No matching binding has a strict cycle. An affine schedule need not exist. |
| `Inconclusive` | Neither proof was recovered. |

Only edges inside a strongly connected component can lie on a cycle.
Icosa drops pieces covered by another piece of the same edge within a
comparison budget. It tests all returns at each depth before extending
the paths. Each step has fresh local variables. All steps share one
parameter binding. Icosa checks each witness against the original named rules.

If needed, the affine scheduler looks for a ranking without locality,
alignment or tie preferences. A strict increase on every required pair
rules out a cycle. Icosa checks the ranking against all scoped orders,
including edges between components. If synthesis stalls, longer walks
and symbolic reachability can still resolve the remaining components.

Replay without `--param` reuses a checked schedule as proof of acyclicity.
Otherwise `--diagnostic-budget` (default 65,536) limits total diagnostic
work and bounds expansion. The original solve retains its own budget.
In Rust and Python an enclosing `Request` also charges the analysis.
Its limit takes precedence on ties. Exhausting a smaller local allowance
returns `Inconclusive` and leaves the request usable. A fixed solver cap, such
as simplex pivots or the solver workspace, returns `Error::Limit`.

`CycleProof::problem` keeps exactly the named point pairs on the cycle.
Removing any one of them breaks that reduced cycle. The original problem
may have others. The reduced problem has no parameters and reproduces the
contradiction. Keep the original [saved solve](replay.md) to reproduce search
decisions, tie order and limits. For finite inputs, `diagnose_cycle` can instead
minimize by whole rule name at a complete binding.

## Check an external schedule

Each question about an order has three forms.

| You want | On all pairs of a relation | On the rules of a problem |
|---|---|---|
| Yes or no | `guarantees` of `Schedule` and `Times` | `is_parallel` for one level |
| One pair that decides it | `Times::counterexample` | `Schedule::carried_dependence` for one level |
| An error unless it holds | | `Problem::check_order`, `Schedule::check` |

`counterexample`, `Error::Violation`, `ClockChange::Violation` and the
[storage checks](storage-proofs.md#reuse-under-an-accepted-order) all return an `OrderWitness`:
`before`, `after`, `parameters`, a `reason` and the `rule`, if a rule required the pair.

| What you have | Check |
|---|---|
| One unique timestamp per instance | `Schedule::from_map(problem, &clock)?` |
| Timestamps with ties that may run in any order | `Schedule::new(problem, Times::from_maps([&clock])?, Notes::default())?` |
| Affine rows with band starts and statement ranks | `Schedule::from_rows(problem, &rows, &starts, &ranks)?` |
| A strict partial order with all transitive pairs | `problem.check_order(&pairs)?` |

The first three return a `Schedule` that you can query, edit and lower.
`Problem` is a cheap handle, so clone it freely.

```rust
use icosa::{Error, Problem, Relation, Schedule, schedule::OrderFailure};

fn main() -> icosa::Result<()> {
    let problem: Problem = "domain = { A[]; B[] }
        data = { A[] -> B[] }".parse()?;
    let Err(Error::Violation(pair)) = problem.check_order(&Relation::default()) else {
        panic!("the order has no pairs")
    };
    assert_eq!((pair.rule, pair.reason), (Some("data".into()), OrderFailure::Unordered));

    let clock = "{ A[] -> [0]; B[] -> [1] }".parse()?;
    let schedule = Schedule::from_map(problem.clone(), &clock)?;
    problem.check_order(&schedule.order(None)?)?;
    Ok(())
}
```

The proposed partial order omitted the data edge. The clock shows that
the original rules still admit a legal execution.

To check many additional obligations under one accepted schedule, use its
[`Times`](storage-proofs.md#guaranteed-order). The same value can
check [layouts and cleanups](storage-proofs.md#reuse-under-an-accepted-order)
and [buffer donations](storage-proofs.md#prepared-donations).

After merging statements, `pullback` gives the original instances the levels
of their images and checks them against the original problem. See the
[affine tests](../tests/pluto.rs).

## Edit a schedule

`edit` applies a list of changes and checks the result once against the
original rules. A **path** lists the child numbers from the root to a group
of levels. The empty path is the root.

| Edit | Effect |
|---|---|
| `Edit::Tile` | Insert `floor(level / size)` for the first levels of a group before them |
| `Edit::Interchange` | Swap two levels of a group |
| `Edit::Strip` | Insert `floor(level / size)` before one level of some statements. Needs a schedule without a split. |
| `Edit::Split` | Give parts of a group to ordered or unordered children |
| `Edit::Mark` | Name a group |

A split keeps groups unordered. Here A and B each precede C. Either can run first.

```rust
use icosa::{Edit, Problem, Solver, schedule::SharedOptions};

fn main() -> icosa::Result<()> {
    let problem: Problem = "domain={ A[i]:0<=i<4; B[i]:0<=i<4; C[i]:0<=i<4 }".parse()?;
    let schedule = problem.solve(&Solver::Shared(SharedOptions::default()))?;
    let phases = schedule.split(0, &[&["A".into(), "B".into()], &["C".into()]], false)?;
    let schedule = schedule.edit(&[phases])?;
    let siblings = schedule.split(0, &[&["A".into()], &["B".into()]], true)?;
    let schedule = schedule.edit(&[siblings])?;
    let tile = Edit::Tile { path: schedule.path("A".into())?, sizes: vec![8] };
    let schedule = schedule.edit(&[tile])?;
    assert!(schedule.guarantees(&"{ A[3] -> C[0]; B[3] -> C[0] }".parse()?)?);
    assert!(!schedule.guarantees(&"{ A[0] -> B[0] }".parse()?)?);
    assert!(!schedule.rust()?.is_empty());
    Ok(())
}
```

`schedule.split(depth, &children, unordered)?` builds an `Edit::Split` from
statement names. Give `Edit::Split` sets instead to divide one statement.
At least two children must partition the instances of a group that has no
children yet. `schedule.path(name)?` finds the group of a statement.

`guarantees` and `order` speak about every allowed execution. `map`, `rust`
and `lower` choose one of them. Take `schedule.serial()` for that execution
as a schedule. It breaks ties by statement and then by coordinates.

To derive the hard edges from reads and writes, start with [access analysis](accesses.md).

### Rewrite groups

`Schedule::paths` visits the groups in tree order. `filter` gives the
instances reaching a group. In a `rewrite` batch, each path and band
ordinal refers to the result of the preceding operation. Split or merge
adjacent bands, tile one band, reorder siblings, change a sequence to a set,
graft a child beside another, splice a fork or replace a subtree. A failed
batch leaves the input intact. Guards and contexts must already follow
from the reachable prefixes and parameter domain.

To change the domain, put the schedule and its direct accesses in a
`schedule::Bound` with `Bound::new(schedule, facts)?`. It has its own `edit` and
`rewrite`, and also `expand` and `extend`. An expansion needs a finite contraction
onto the original instances. Only pure reads may repeat. An extension needs a
placement for each added instance and explicit orders. Both operations take the new
candidate and its access facts. Every change checks the orders of those facts.
`bound.schedule()` is an ordinary schedule. Its JSON keeps these orders, but not the facts.

## Generate Rust loops

```rust
use icosa::{Edit, Problem, Solver, Values, schedule::Split};

fn main() -> icosa::Result<()> {
    let problem: Problem = "domain=[N]->{S[i,j]:0<=i<N and 0<=j<N}
        deps={S[i,j]->S[i,j+1];S[i,j]->S[i+1,j-1]}".parse()?;
    let schedule = problem.solve(&Solver::default())?;
    let tiled = schedule.edit(&[Edit::Tile { path: vec![], sizes: vec![8, 4] }])?;
    let symbolic = tiled.rust()?;
    let known = Values::from([("N".into(), 64.into())]);
    let fixed = icosa::schedule::rust(&tiled.lower(&known, Split::Ordered)?)?;
    assert!(symbolic.contains("fn run") && fixed.contains("fn run"));
    Ok(())
}
```

`rust` prints the loops of `lower` for symbolic parameters. Call `lower`
yourself to fix parameters, to choose a split or to consume the loops.

| Split | Loops |
|---|---|
| `Split::Ordered` | Cut the outermost varying loop where the set of active statements changes, and share equal work. The default of `rust`. |
| `Split::Whole` | One loop per level. Choose it if the caller can stop a loop at run time. |

Both visit every instance once, in the order of `map`. A level must be an
affine form or one floor of an affine form. A schedule with another level,
such as `{ A[i] -> [i % 2, i] }`, can be checked, edited and saved, but
`lower` returns `Unsupported`.

The generated `run` accepts `&BTreeMap<String, i128>` and a callback
`FnMut(&str, &[i128])`. It reads every parameter and
[selects plain i64 or checked i128 arithmetic](design.md#scan-arithmetic).
An overflow or a missing parameter is an error before the first callback,
even if no iteration needs that parameter. The
[execution tests](../tests/loops.rs) compare complete traces
from compiled code with checked plans.

### Consume the loops

`lower` returns a list of `LoopNode` values to run in order.

| Node | Meaning |
|---|---|
| `Let` | Bind `index` to one floor, then run `body` |
| `If` | Run `body` once if all conditions of one list in `any` hold |
| `Scan` | Run `body` for each value in the union of `ranges`, in increasing order and once per value |
| `Call` | Call the statement with coordinates `0..arity` |

A `LoopRange` applies only if all conditions of its `guard` hold. It runs from
the largest `lower` to the smallest `upper` and keeps the values equal to
`phase` modulo `step`. Round each lower bound up and every other floor down,
including for negative values.

`Scan::level` is the level of the schedule that a loop runs over.
`schedule.mark_parallel(&mut nodes)?` sets `parallel` on each scan whose level
carries no required pair. A node prints as pseudocode.

`LoopIndex::terms(&form)` reads the variables of a form. A `Coordinate` belongs
to the statement, an `Outer` index is a level of the schedule and a `Floor`
is an intermediate value. Each is bound by an enclosing `Let` or `Scan`. A
`Parameter` comes from the caller.

### C and CUDA

The [C backend](../backends/c) consumes the same nodes.
Use `icosa_c::emit(&schedule.lower(&known, Split::Ordered)?, &Options::default())?`
for a C11 callback loop in 64-bit arithmetic, with optional OpenMP. Rust supports wider integer ranges.

The [CUDA backend](../backends/cuda) also needs the operation and buffer
layout. It checks which lanes can run together and emits CUDA C++ for
independent maps and triangular recurrences. A callback alone gives no
information about memory hazards between lanes.

## Parallel execution

A `Context` owns a reusable worker pool. Without one, parallel operations
use the current Rayon pool or its shared default. Use `Context::new(1)?`
for serial execution. A build with `--no-default-features` omits Rayon and
rejects larger pools.
Small problems stay serial, and more workers can be slower. Measure your own.

## Limit one request

```rust
use icosa::{Problem, Request, Solver, runtime::{Context, Work}, schedule::AffineOptions};
use std::time::{Duration, Instant};

fn main() -> icosa::Result<()> {
    let problem: Problem = "domain={ A[]; B[] }\nread={ A[] -> B[] }".parse()?;
    let solver = Solver::Auto(AffineOptions::default());
    let pool = Context::new(1)?;
    let request = Request::new(Some(50_000), Some(Instant::now() + Duration::from_secs(2)));
    let result = pool.run(|| request.run(|| problem.solve(&solver)));
    println!("Pivots used: {}", request.count(Work::Pivot));
    result?;
    Ok(())
}
```

A request runs once. Keep a clone to call `cancel()` from another thread. Each
library job shares the same allowance, including validation and solver retries.
Use `total()` and `count()` even after an error. Cancellation, a deadline and
a spent budget return `Error::Cancelled`, `Error::Deadline` and `Error::Limit`.
Checks are cooperative. See [work units](configuration.md#work-and-time-limits).

The request follows the thread that calls `run` and the pool jobs it starts.
Work on a thread you spawn yourself runs outside it. In Python, wrap
operators and other algebra in [`Request.run`](../python/README.md#bound-algebra-and-operators).
