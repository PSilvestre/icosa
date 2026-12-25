# Design

One crate keeps exact integer algebra separate from schedule policy. The
algebra has no concept of a schedule. The scheduler has no concept of a
device, a tensor or a program. Callers own that policy.

## From rules to a checked schedule

```text
domain + named rules → Problem → Solver → candidate levels
                          │                      │
                          └── original rules ──► check ──► Schedule
                                                             │
                              order, plans, memory, files, generated loops
```

- A **domain** declares every instance, including isolated work.
- A **rule** relates instances and has a name. `->` requires an order, `~!`
  asks for equal time and `~` asks for a short distance. Changing the kind
  of a rule never changes its pairs.
- A **solver** proposes a schedule. It may simplify, group or restrict the
  problem while it searches.
- The **check** tests the proposal against every original rule, within the
  original domain. A `Schedule` exists only after it. Solvers, edits, maps from
  outside and files all pass through the same check.

| Operator | Rust constructor | Meaning |
|---|---|---|
| `->` | `Rule::before` | Strict order for every pair |
| `~!` | `Rule::align` | Same time where possible |
| `~` | `Rule::near` | Small worst distance |

Alignment and proximity are independent. If you want both, state both.
`Goals` adds or reprices preferences for one solve and leaves the problem
unchanged. A preference never overrides a required order.

These outcomes stay distinct in every interface.

| Outcome | What it tells you |
|---|---|
| `Violation` | This candidate reverses a named pair, or leaves it in either order if `unordered` is set. Another candidate may be legal. |
| `Cycle` | The required pairs contradict each other at one binding. No schedule exists. |
| `Exhausted` | No clock in the searched family is legal. |
| `Stalled` | The heuristic search stopped. Nothing is proved. |
| `Limit`, `Deadline`, `Cancelled` | The question is undecided. |

## What owns each decision

Algebra and solving

| File in `src/` | Responsibility |
|---|---|
| `lib.rs` | Public types and errors |
| `int.rs`, `name.rs`, `runtime.rs` | Exact integers, names, worker pools, request work and solver workspace |
| `matrix.rs` | Contiguous integer matrices, lattice operations and basis reduction |
| `linear/mod.rs`, `linear/branch.rs` | Exact simplex and cuts. Branch and bound under a pivot allowance. |
| `linear/integer.rs` | Complete integer feasibility and minima: a short branch and bound, then basis reduction |
| `linear/lex.rs`, `linear/lex/` | Ordered simplex for a tuple minimum, also with symbolic inputs |
| `polyhedron/` | Rational polyhedra, duality, hulls, signed cones and the [bounded reference algorithm](proofs/finite-projection.md) |
| `solver.rs`, `solver/affine.rs` | Formulas, affine forms and projection |
| `solver/definitions.rs` | Hidden variables as floors, and executable pieces |
| `solver/endpoints.rs` | The optimum of a union as a function of its inputs |
| `solver/coverage.rs` | Subtraction, inclusion and restriction to a scope |
| `solver/reduce.rs` | Merging of conjunctions and removal of implied tests |
| `solver/count.rs`, `solver/count/` | [Counts, sums and maxima](counting.md) |
| `parser.rs`, `parser/` | ISL integer syntax and native named rules with shared expression parsing |
| `algebra.rs`, `algebra/space/` | `Union`, `Set` and `Relation` with their operations |
| `algebra/{shape,builder,interchange}.rs` | Tuple spaces, typed construction, import and export of constraints |
| `algebra/piece.rs` | Conditions, floors and values that a caller can run |
| `algebra/cardinality/`, `algebra/extrema/` | Guarded counts, moments and quasipolynomials. Vertices, affine hulls and strides. |
| `algebra/comparison.rs` | Optional per-space ranges for repeated equality and subset tests. Callers own indexing and lookup order. |
| `algebra/closure.rs`, `algebra/closure/` | Paths, symbolic lengths and exactness, prepared scopes, demand and its boxes |
| `algebra/flow.rs`, `algebra/flow/` | Conflict order, reaching definitions and next mutations |

Scheduling

| File in `src/schedule/` | Responsibility |
|---|---|
| `../schedule.rs` | `Rule` and `Problem`, the scope of rules and the reuse of an earlier shared clock |
| `goals.rs` | Tiers, weights, temporary preferences and tie order, resolved against the rules |
| `solve/mod.rs` | `Solver`: its names, defaults and the retry of `Auto` |
| `solve/file.rs` | Files of solves and schedules |
| `search/` | Shared clocks: offset bounds, candidate search and preference costs |
| `pluto.rs`, `pluto/` | Affine rows: search routes, component order, coefficient constraints and bands |
| `pluto/rows.rs` | Affine rows as the levels of a schedule, and back |
| `loops/mod.rs` | `Level`, `Entry` and `Times`, including fork insertion and entry validation |
| `loops/order.rs` | The one comparison of two entries, with every query and check that uses it |
| `loops/partial.rs` | `Schedule` and `Notes`: the check, one serial execution, bands and plans |
| `loops/partial/{band,edit,transform}.rs` | Levels from maps, edits, pullbacks and changes of the instance set |
| `loops/partial/variants.rs` | The moves of a guided search |
| `loops/program.rs`, `loops/program/` | Levels to loops: bounds, cuts of a scan and tests that enclosing loops prove |
| `loops/emit.rs`, `loops/emit/width.rs` | Rust source and the choice of `i64` or `i128` |
| `prepared/` | Clocks from outside, storage reuse, last readers and donation |
| `dependence/` | Access phases, frozen effects, conditional validity and reductions |
| `diagnostics/`, `explain.rs` | Conflict and cycle proofs, and the record of a search |
| `trace.rs`, `memory.rs` | Checked finite plans, and buffers for them |
| `retention.rs`, `retention/` | Physical and logical usage for a supplied layout, capacity checks and symbolic peaks |
| `execution/` | Serial work, slot planning and pool measurements over finite bindings |
| `execution/objectives.rs`, `execution/objectives/` | Ranking, shared clock search, frontier repricing, guided improvement and file replay |

Outside the crate

| Folder | Responsibility |
|---|---|
| `python/`, `plot/` | Bindings and drawings over the public Rust interface |
| `backends/c/`, `backends/cuda/` | C loops from the loop nodes. CUDA kernels for checked wave orders. |
| `adapters/isl-tree/` | Exchange of ISL schedule trees |
| `examples/decode/lane.rs` | A caller policy for prefixes, termination and cleanup |

A caller decides which reads keep storage alive, which axis is a microbatch
and which rules to request. Library code never branches on a statement name.

## Algebra

Sets and relations are unions of conjunctions of affine equalities,
inequalities, disequalities and congruences, with hidden integer witnesses.
Every operation is exact over the integers. `Set` and `Relation` share one
generic `Union`.

- **Numbers.** `Int` stores small values inline and grows when needed.
  Overflow never changes an answer.
- **Projection.** Eliminate a variable through an equality or its bounds where
  this is exact over the integers. Otherwise keep it as a hidden variable.
  Projection never enumerates residues and never adds a conjunction.
- **Hidden variables.** Subtraction, executable pieces and some counts need each
  one as a floor.
  A parametric search finds the exact domain where a witness exists. It has
  fixed limits and returns `Limit` when it reaches one.
- **Integer search.** Branch and bound runs first with a small allowance.
  [Basis reduction](proofs/integer-search.md) then finishes any remaining case.
- **Extrema.** `lex_min` and `lex_max` return one affine piece per region of the
  inputs. The optima of the conjunctions compete, so one without an optimum
  matters only where it wins. An input with points but no extremum makes the
  call return `Unbounded`. `first` and `last` leave that input out.
- **Closure.** `Closure` reports whether its graph is exact or an upper bound.
  Only an exact graph proves a path.
- **Counting.** See [how counting works](counting.md).

An empty piece keeps its declared space, so a composition cannot silently
lose a statement. A budget failure is an error and never an approximate set.

## Schedulers

### Shared clocks

`Solver::Shared` gives every statement the same linear clock and searches
for one offset per statement. Offsets satisfy difference constraints, which
a graph search solves. Branch and bound ranks the named preferences. The
family is small, so an exhausted search proves that no clock in it works.
`Execution` uses it to rank clocks by intervening work or live bytes over a
bounded range of parameters.

### Pluto-style bands

`Solver::Pluto` finds one affine row per statement at a time, following
[Pluto](https://github.com/bondhugula/pluto) and the
[ISL scheduler](https://libisl.sourceforge.io/user.html#Scheduling).

1. Require a nonnegative distance on every pair still tied. The affine Farkas
   lemma turns this into linear constraints on the coefficients. Fractional
   vertices are checked against the [integer pairs](parity.md#integer-schedule-certificates).
2. Require a new independent direction for each statement that still needs one.
3. Align what can be aligned, then minimize the growth and size of the worst
   proximity distance, then the coefficients.
4. When a band cannot grow, keep the tied pairs and start another band. Order
   final ties by statement rank.

With explicit goals, each row compares the tiers in order. Within a tier it
minimizes the weight of proximity rules without a bound, then their growth,
then their constant distance plus the penalties for missed alignments. The
search is greedy across rows. It gives no optimum for the whole schedule.

Large problems do not fit one dense model. Above a size threshold, or when
the [workspace](configuration.md#solver-workspace) runs out, the solver splits
the dependence graph into components, tries shared loop axes and fits offsets
on the graph. `Fusion` selects between joint, automatic and separate search.

`Solver::Feautrier` maximizes the number of whole dependences each row
carries. It often needs fewer rows and may lose parallelism.

### Search diagnostics

```rust
use icosa::schedule::explain::Explanation;
use icosa::{Problem, Request, Solver};

let p: Problem = "domain={S[i]:0<=i<=5}\nprev={S[i]->S[i-1]}".parse()?;
let request = Request::default();
let (result, report) = Explanation::run(|| request.run(|| {
    let schedule = p.solve(&Solver::default())?;
    schedule.is_parallel(0)?;
    Ok(schedule)
}));
let schedule = result?;
assert_eq!(report.carried[0].witness.rule, "prev".into());
# Ok::<(), icosa::Error>(())
```

Wrap one solve inside the worker context. The report's `solver`
names the requested policy. Each attempt's `solver` names the concrete
algorithm. With `Solver::Auto`, a Pluto stall ends the current phase
and starts Feautrier from the original scoped rules. The report observes
the actual search, including retries. An attempt can produce a candidate
before the original rules have been checked. The outer result includes
the check and any later query. `carried` holds one required pair for each
level that `is_parallel` found serial inside the call.

Work is the change during each phase, including preliminary heuristics and
visits to sibling components. Peak bytes are the request high-water mark at
that point. With no active request both counters are zero. The strategy names
the main route through a phase.

| Strategy | Route |
|---|---|
| `directions` | Try fixed slopes |
| `model` | Search the coefficients |
| `scalar` | Order statements before their loops |

A stalled component lists strict links still under consideration, with
original statement names. Its row count is local to that component.
These links can include unrelated or infeasible edges. To check for an instance cycle
at one binding, call `problem.diagnose_cycle(&params, limit)`
separately. A missing cycle leaves affine feasibility open.

### Symbolic cycle analysis

```rust
use icosa::schedule::CycleAnalysis;
use icosa::{Case, Problem, Request, Solver, Values};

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

### Files

A [`Case`](replay.md#the-files) stores one solve and `Schedule::to_json` stores one
checked schedule. Both write algebra, names and exact integers as text.

- The writer reads its own text back and returns an error if a set or a relation
  would change its meaning. Temporary preferences keep their original pairs,
  so replay scopes them inside the request.
- The reader builds every value with its own constructor. A schedule passes the
  same check as a new one, and claimed band flags are never stored.
- Deadlines, cancellation and worker pools belong to the process that runs the
  solve.

### Finite memory plans

`Memory` models one output per instance of a declared statement.
`buffer` takes a constant size. `buffer_expr` evaluates an integer expression
once per producer for each parameter assignment. Arithmetic is exact, with
floor division and Euclidean remainder. The result must be in `1..=u64::MAX`.
All instances of that producer have the same size in the resulting plan.
The caller names required rules that use it. Multiple reads by one consumer
count once. Additional ordering edges do not extend the lifetime. Supply a
final read or release event for storage retained through the end of a plan.
Unmodeled outputs contribute zero. This is one storage pool without
alignment, aliasing, in-place donation or allocator overhead.

`CheckedPlan` retains the parameter assignment and the verified pairs
of each required rule, grouped by source statement. Each pair takes two
event indices. Empty groups preserve valid declarations on empty inputs.
Indices identify events in plan traversal order. Events in an unordered
step remain incomparable. Clones share the immutable plan.

`Memory::measure` uses these pairs directly. `Memory::analyze` first
checks a supplied plan against the domain and scoped rules. Both count
each output from allocation through its last reader, inclusive. A producer with no readers uses scratch space during its own
execution. Sequence points run one by one. An unordered step allocates
every output before freeing anything, allowing all siblings to overlap.
The peak is exact under those assumptions. For each output choose the
smallest adequate free slot. If none fits, grow the largest free slot in
the plan or create a slot when all are occupied. Allocate those final
capacities before execution. The pool can exceed peak live bytes.

`Memory::schedule` starts with the ordinary finite linearization. It tries
building a topological order forward and backward. Each search minimizes
the immediate change in retained bytes among ready events. Forward, the
last reader releases its input. Backward, the first reader encountered
adds that input to the set needed by the suffix. Break ties by smaller
allocation, then baseline order. Recheck each new order against the
original problem.

`with_budget` limits total reserved bytes for every entry point. A candidate
within budget always wins over one outside it. Among fitting plans prefer
lower peak, then lower reserved bytes, keeping the baseline on equal cost.
If none fits, `Error::MemoryBudget` reports the cap and the smallest pool
tried. A lower peak can require a larger pool. Stop early when reserved bytes
reach the largest sum of input and output bytes required by any one event.
Both ordering and slot selection are heuristics. The scheduler does not
optimize soft goals or prove that a memory cap is infeasible.

The enumeration limit applies independently to domain size and total rule
pairs. A request charges one `Work::MemoryEvent` per greedy selection and
per event in each allocation pass. Building the allocation graph charges
traversal work for nodes and selected read pairs. A new measurement of a
checked plan skips enumeration and validation.

## Levels and loops

A `Schedule` gives every instance a list of levels. A level is
`floor(value / divisor)` for an affine `value`. The first level where two lists
differ orders the two instances, or leaves them unordered if the level says so.
Branch levels are constants that select a child, and their values spell the
path of an instance. Levels in the tail only break ties. This one form holds
shared clocks, affine rows, tiles and nested groups.

| Proved for every parameter value | Not proved |
|---|---|
| The levels cover every instance of the domain exactly once | That a schedule is optimal |
| Every pair of every required rule runs in order in each allowed execution | That the rules cover every hazard of the program |
| `permutable` and `coincident` flags from `bands` | Which levels are worth running in parallel |

`serial` chooses one execution. It keeps every level and appends the statement
rank and the original coordinates where they are needed to make each timestamp
unique. The exported map, the finite plan and the generated code share
this order.

`lower` computes bounds, strides and guards for each prefix and returns
[loop nodes](scheduling.md#consume-the-loops). The Rust emitter and the
[C backend](../backends/c) consume them. A call keeps the exact
integer guard unless the enclosing loops already prove it.

Limits of this form

- Unordered groups must nest. Groups that overlap without nesting cannot be
  expressed. `check_order` accepts such an order as explicit pairs.
- A level that is not one floor of an affine form, such as `i % 2`, can be
  checked, edited and saved. `lower` returns `Unsupported` for it.
- A schedule holds at most 128 nested branches.

### Scan arithmetic

The emitter bounds every intermediate value before the first callback. If all
parameters fit in 32 bits and the bound proves that nothing can overflow, the
scan uses `i64`. Otherwise it uses `i128` with a check on every operation. The
choice never changes in the middle of a scan, since a retry could repeat
side effects. The scan reads every parameter it uses before the first callback.

## Parallel work and reproducibility

A [`Context`](scheduling.md#parallel-execution) owns a worker pool. Results,
witnesses and errors are published in a fixed order, so an answer does not
depend on the number of workers. The same holds for the work charged to a
[`Request`](configuration.md#work-and-time-limits). Integer branching always runs
in order. Only independent queries and the row updates of large tables run in
parallel.

## Contributing

`just verify` includes the C and CUDA backends.
`just adapter-test` checks the ISL adapter and needs the ISL headers.
Test behaviour through the public API in `tests/`.
`deslop-please` reviews module boundaries, with
[scoped exceptions](../.config/deslop.allow).
