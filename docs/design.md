# Design

The `icosa` crate keeps exact integer algebra separate from schedule policy.
The algebra has no concept of a schedule. `icosa-planning` ranks checked
schedules by time and storage. It uses only the public interface of `icosa`,
which does not depend on it. Callers name the statements, tensors,
machines, links and memory pools. The scheduler only sees rules, durations,
capacities and bytes.

## From rules to a checked schedule

```text
domain + named rules → Problem → Solver → candidate levels
                          │                      │
                          └── original rules ──► check ──► Schedule
                                                             │
                              order, plans, files, generated loops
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

A rejected candidate, a proved cycle, an exhausted clock family, a stalled
search and an undecided question stay distinct in every interface. See the
[error names](configuration.md#error-names).

## What owns each decision

Algebra and solving

| File in `src/` | Responsibility |
|---|---|
| `lib.rs` | Public types and errors |
| `int.rs`, `name.rs`, `runtime.rs` | Exact integers, names, worker pools, request work and solver workspace |
| `matrix.rs` | Contiguous integer matrices, lattice operations and basis reduction |
| `projection_reference.rs` | A forced route and counters for the bounded projection, in builds with `--cfg icosa_diagnostics` |
| `linear/mod.rs`, `linear/branch.rs` | Exact simplex and cuts. Branch and bound under a pivot allowance. |
| `linear/integer.rs` | Complete integer feasibility and minima: a short branch and bound, then basis reduction |
| `linear/lex.rs`, `linear/lex/` | Ordered simplex for a tuple minimum, also with symbolic inputs |
| `polyhedron/` | Rational polyhedra, duality, hulls, signed cones and the [bounded reference algorithm](proofs/finite-projection.md) |
| `solver.rs`, `solver/affine.rs` | Formulas, affine forms and projection |
| `solver/linear.rs`, `solver/hull.rs` | Congruences as integral quotients, and the way from a formula to the linear layer |
| `solver/difference.rs`, `solver/components.rs` | Difference constraints as a graph, and strongly connected components |
| `solver/definitions.rs` | Hidden variables as floors |
| `solver/piece.rs` | Conditions, floors and values that a caller can run |
| `solver/envelope.rs` | Bounds of one loop from the constraints of the inner ones |
| `solver/endpoints.rs` | The optimum of a union as a function of its inputs |
| `solver/coverage.rs` | Subtraction, inclusion and restriction to a scope |
| `solver/reduce.rs` | Merging of conjunctions and removal of implied tests |
| `solver/count.rs`, `solver/count/` | [Counts, sums and maxima](counting.md) |
| `parser.rs`, `parser/` | ISL integer syntax and printing |
| `algebra.rs`, `algebra/space/union.rs` | `Union`, `Set` and `Relation` with their set operations |
| `algebra/space/coordinates.rs`, `algebra/space/endpoints.rs` | Selection and comparison of coordinates. Products, restriction, projection and composition of tuple spaces. |
| `algebra/space/{functions,pointwise,evaluate,points}.rs` | Partial functions, arithmetic, prepared evaluation, extrema and axis bounds. Samples and enumeration. |
| `algebra/space/view.rs` | Borrowed access to stored pieces inside the crate |
| `algebra/space/image.rs` | Substitution of affine outputs in compositions and image tests |
| `algebra/{shape,builder,interchange}.rs` | Tuple spaces, typed construction, import and export of constraints |
| `algebra/piece.rs` | The conjunctions of a set or relation in executable form |
| `algebra/cardinality.rs`, `algebra/quasipolynomial.rs`, `algebra/extrema/` | Guarded counts, moments and quasipolynomials. Vertices, affine hulls and strides. |
| `algebra/comparison.rs` | Optional per-space ranges for repeated equality and subset tests. Callers own indexing and lookup order. |
| `algebra/closure.rs`, `algebra/closure/` | Paths, symbolic lengths and exactness, prepared scopes, demand and its boxes |
| `algebra/flow.rs`, `algebra/flow/` | Conflict order, reaching definitions and next mutations |

Scheduling

| File in `src/schedule/` | Responsibility |
|---|---|
| `../schedule.rs` | The public names of the scheduler |
| `problem.rs`, `problem/text.rs` | `Rule` and `Problem`, the scope of rules and the reader of named rules |
| `text.rs` | Algebra, names and exact integers as text in files |
| `goals.rs` | Tiers, temporary preferences and tie order, resolved against the rules |
| `solve/mod.rs` | `Solver`: its names, defaults and the retry of `Auto` |
| `solve/file.rs` | Files of solves and schedules |
| `search/` | Shared clocks: offset bounds, candidate search, preference costs and the reuse of an earlier clock |
| `pluto.rs`, `pluto/` | Affine rows: component order, coefficient constraints and bands |
| `pluto/route.rs` | Which search to try, and in which order |
| `pluto/state.rs` | The options, budget and limits that the searches of one solve share |
| `pluto/dense.rs` | The dense model of a small problem or component, with its allowance |
| `pluto/links.rs` | The pairs that rows must order, with the proofs that equal links share |
| `pluto/rows.rs` | Affine rows as the levels of a schedule, and back |
| `loops/mod.rs` | `Level`, `Entry` and `Times`, including fork insertion and entry validation |
| `loops/clock.rs` | One linear time formula with an offset per statement |
| `loops/order.rs` | The one comparison of two entries, with every query and check that uses it |
| `loops/partial.rs` | `Schedule` and `Notes`: the check, one serial execution, bands and plans |
| `loops/partial/{band,edit,transform}.rs` | Levels from maps, edits, pullbacks and changes of the instance set |
| `loops/program.rs`, `loops/program/` | Levels to loops: bounds, cuts of a scan, tests that enclosing loops prove, the overflow proof and pseudocode |
| `loops/emit.rs` | Rust source |
| `prepared/` | Clocks from outside, storage reuse, last readers and donation |
| `dependence/` | Access phases, frozen effects, conditional validity and reductions |
| `diagnostics/`, `explain.rs` | Conflict and cycle proofs, and the record of a search |
| `trace.rs` | Checked finite plans |

Planning

| File in `planning/src/` | Responsibility |
|---|---|
| `memory.rs` | Reusable slots for the outputs of a finite plan |
| `retention.rs`, `retention/` | Physical and logical usage for a supplied layout, capacity checks and symbolic peaks |
| `timeline.rs` | A finite plan on resources with capacities |
| `objectives.rs`, `objectives/` | Measurements, ranking, frontier repricing, guided improvement and ranking files |
| `text.rs` | Names and byte counts as text in files |
| `bin/icosa-replay.rs` | The command line tool |

Outside both crates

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
`Objectives::rank` in `icosa-planning` uses it to rank clocks by intervening work or live bytes over a
bounded range of parameters.

### Pluto-style bands

`Solver::Pluto` finds one affine row per statement at a time, following
[Pluto](https://github.com/bondhugula/pluto) and the
[ISL scheduler](https://libisl.sourceforge.io/user.html#Scheduling).

1. Require a nonnegative distance on every pair still tied. The affine Farkas
   lemma turns this into linear constraints on the coefficients. Fractional
   vertices are checked against the integer pairs, as described below.
2. Require a new independent direction for each statement that still needs one.
3. Align what can be aligned, then minimize the growth and size of the worst
   proximity distance, then the coefficients.
4. When a band cannot grow, keep the tied pairs and start another band. Order
   final ties by statement rank.

With explicit goals, each row compares the tiers in order. Within a tier it
minimizes the weight of proximity rules without a bound, then their growth,
then their constant distance plus the penalties for missed alignments. The
search is greedy across rows. It gives no optimum for the whole schedule.

**Search routes.** `pluto/route.rs` tries these searches in order:

1. The unit row, if every statement has one loop and every preference has distance zero.
2. One dense model, if loops + statements + distinct links are at most 48.
3. Components: shared loops, scalar cuts and offsets on the dependence graph, first with one inner order for all outer steps, then without.
4. If there are preferences, the same list for the required orders alone. The offsets are then fitted to the preferences.

A search gives way when it stalls, reaches a fixed cap other than `budget`, or does not fit the [workspace](configuration.md#solver-workspace). A dense model that another attempt follows gets 8,192 work units. Each unit of `budget` pays for at most 1,024 units of a dense model. Request work, cancellation and a spent `budget` end the solve. If every search fails, the first limit is reported, otherwise a stall.

`Fusion::Joint` uses only 1 and 2. `Separate` starts at 3 with a scalar cut, and so does `Auto` when every producer must finish before any consumer. Fusion joins at most 64 statements, a weighted scalar row keeps at most 4 together, and components nest at most 64 deep. Rows from components are not Pluto's: they can cut a tileable band that the dense model keeps.

**Integer certificates.** A rational vertex proves an integer statement when all
its lifted coordinates are integral, including quotient variables. Every
integral recession direction can be taken arbitrarily often from an integer
base point. The solver keeps those generators and skips integer-empty pieces.
When fractional vertices remain, it checks the candidate row on the original
integer pairs. Each violating pair adds a necessary inequality and takes
another attempt from the same budget. The
[tests](../tests/linear/integer_hull.rs) cover validity, alignment, proximity
and Feautrier rows.

`Solver::Feautrier` maximizes the number of whole dependences each row
carries. It often needs fewer rows and may lose parallelism.

To inspect a search, see [search diagnostics](scheduling.md#search-diagnostics),
[symbolic cycle analysis](scheduling.md#symbolic-cycle-analysis) and
[saved solves](replay.md). Buffers for a finite plan have a
[model of their own](memory.md#finite-memory-plans).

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
[loop nodes](loops.md#consume-the-loops). The Rust emitter and the
[C backend](../backends/c) consume them. A call keeps the exact
integer guard unless the enclosing loops already prove it.

A [`Shape`](loops.md#control-the-form) acts at each level in a fixed order: cuts around regions,
separation, copies, marks. Each step splits the ranges of a scan into cells that run one after
another, and every statement keeps its own guard. So a request can change the loops but not the
instances or their order. Generation stops after 16384 calls and cells beyond one per statement.

Limits of this form

- Unordered groups must nest. Groups that overlap without nesting cannot be
  expressed. `check_order` accepts such an order as explicit pairs.
- A schedule holds at most 128 nested branches.

### Scan arithmetic

`LoopNode::parameter_limit` proves a range of parameters in which no
intermediate value overflows `i64`. There the scan uses plain `i64`
arithmetic. Outside it every operation is checked, in `i128` for Rust and
`int64_t` for C, and the scan first runs without callbacks. So an overflow is
an error before the first callback. The scan reads every parameter before that.

## Parallel work and reproducibility

A [`Context`](scheduling.md#parallel-execution) owns a worker pool. Results,
witnesses and errors are published in a fixed order, so an answer does not
depend on the number of workers. The same holds for the work charged to a
[`Request`](configuration.md#work-and-time-limits). Integer branching always runs
in order. Only independent queries and the row updates of large tables run in
parallel.

## Contributing

`just verify` runs the checks to pass before every commit. CI runs it next to
the `ci-*` recipes of the `justfile`, one job each. The comment above each
recipe names the tools that it needs.
Test behaviour through the public API in `tests/`.
`deslop-please` reviews module boundaries, with
[scoped exceptions](../.config/deslop.allow).
