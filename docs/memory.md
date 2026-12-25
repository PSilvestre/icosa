# Memory planning

| Question | API |
|---|---|
| How many bytes does a finite plan need? | `Memory::measure` |
| Can reordering the same events reduce the pool? | `Memory::schedule` |
| Which clock works across several input sizes? | [`Objectives::rank`](objectives.md) with `slots` |
| What stays live with a fixed layout? | [`Retention`](retention.md) |
| Can two writes safely share a cell? | [Storage proofs](storage-proofs.md) |

Run `cargo run --locked -p icosa-planning --example diagnose` to see how delaying four
reads raises peak storage from 128 MiB to 512 MiB. The [example](../planning/examples/diagnose.rs)
models declared buffers and their last reads. It excludes allocator overhead.

## Schedule a finite input for memory

Measure the order you selected, or search for a smaller pool.

```rust
use icosa_planning::memory::Memory;
use icosa::{Problem, Values};

let problem: Problem = "domain={A[i]:0<=i<8;B[i]:0<=i<8}
    read={A[i]->B[i]}".parse()?;
let memory = Memory::new().buffer("A", 128, ["read"]);
let plan = problem.linearize(&Values::new(), 16)?;
assert_eq!(memory.measure(&plan)?.peak_bytes(), 1024);

let out = memory.schedule(&problem, &Values::new(), 16)?;
assert_eq!(out.peak_bytes(), 128);
assert_eq!(out.capacities(), [128]);
# Ok::<(), icosa_planning::memory::Error>(())
```

Every A produces 128 bytes. Executing each B immediately after its A lets
all eight outputs use a single slot. Declare **all** rules that read each
output. Required rules outside that list still constrain order. An empty
list models scratch space. `Memory::measure` accepts a checked plan from
`instantiate`, `linearize` or `check_plan`. Use `Memory::analyze` for an
unchecked `Plan`, including unordered steps. Both preserve execution order.
See [Python memory queries](../python/README.md#finite-memory-plans).

For a parameterized size, use
`Memory::new().buffer_expr("A", Expr::var("N") * 16, ["read"]).with_budget(4096)`.
Supply `N` in the plan parameters. Each A gets the same number of bytes.
The budget caps the sum of all slot capacities, including idle slots.
Measurement, analysis and scheduling return `memory::Error::Budget` if no plan fits.
Every other error is `memory::Error::Icosa`.

Among the orders it tries, the scheduler prefers a lower peak and then
a smaller pool. It can trade parallelism for memory. A failed search
does not prove that the budget is infeasible. See the
[finite memory model](#finite-memory-plans) and run
`cargo run --locked -p icosa-planning --example memory` for a comparison with affine schedules.

## Finite memory plans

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
If none fits, `memory::Error::Budget` reports the cap and the smallest pool
tried. A lower peak can require a larger pool. Stop early when reserved bytes
reach the largest sum of input and output bytes required by any one event.
Both ordering and slot selection are heuristics. The scheduler does not
optimize soft goals or prove that a memory cap is infeasible.

The enumeration limit applies independently to domain size and total rule
pairs. A request charges one `Work::Caller` per greedy selection and
per event in each allocation pass. Building the allocation graph charges
traversal work for nodes and selected read pairs. A new measurement of a
checked plan skips enumeration and validation.

## Optimize intervening work and live bytes

```rust
use icosa_planning::memory::Memory;
use icosa_planning::objectives::{Candidate, Cost, Machine, Metric, Objectives, Source, Tier};
use icosa::{Problem, schedule::SharedOptions};

let problem: Problem = "domain=[N]->{P[i]:0<=i<N; R[i]:0<=i<N}
    read={P[i]->R[i]}
    near={P[i]~R[i]}".parse()?;
let family = SharedOptions::default();
let memory = Memory::new().buffer("P", 128, ["read"]).with_budget(128);
let mut tiers = vec![Tier::Worst(Cost::Metric(Metric::SlotPeak))];
tiers.extend(Tier::goals(&problem, &family, Metric::Work)?);
let model = Objectives {
    context: "[N]->{[]:1<=N<=8}".parse()?,
    machine: Machine::Serial { limit: 32, costs: [("P".into(), 3)].into(), slots: Some(memory) },
    storage: None,
    tiers,
};
let candidates = [Candidate { name: "all".into(), source: Source::Family(family) }];
let ranking = model.rank(&problem, &candidates)?;
assert!(ranking.winner.is_some());
let best = ranking.best().unwrap();
assert_eq!(best.worst(&Metric::SlotPeak), Some(&128.into()));
assert_eq!(best.worst(&Metric::Work("near".into())), Some(&0.into()));
# Ok::<(), icosa::Error>(())
```

For small problems, search for one shared clock across a bounded parameter
context. Every hard order holds globally. The measurements and memory cap
apply to the context only. Each instance costs one unit by default.
`Metric::Work` counts the work strictly between the endpoints, including
within one tick. The budget always applies. Live and reserved bytes rank
only where a tier names them. The search tries statement permutations and
offsets under `SharedOptions::budget`. The
[tests](../planning/tests/planning/execution/mod.rs) cover both cases below.

### Keep a send out of the loop

```text
domain = [N] -> { Send[0]; Token[0,i] : 0 <= i < N; Wait[1] }
chain  = { Token[0,i] -> Token[0,i+1] }
order  = { Send[0] -> Wait[1] }
near   = { Send[0] ~ Wait[1] }
```

`Send` is one tick before `Wait` whether it runs before or after the tokens.
Counting the work in between separates the two. With
a cost of three per `Token`, sending after the loop costs 0. If `Send`
must come first, the cost is 12 at N = 4. This is a count of work and no
prediction of elapsed time.

### Fit a clock to memory

```text
domain = { P[i] : 0 <= i < 4; R[i] : 0 <= i < 4 }
read   = { P[i] -> R[i] }
late   = { P[3] ~! R[0] }
```

`late` prefers to delay every `R` by three ticks, which keeps four buffers
alive. With 128 bytes per buffer and a budget of 128 bytes, the search
alternates `P` and `R` and reuses one buffer. With 127 bytes there is no
winner, and `Ranking::best` gives the closest schedule with its violation.

## Count live bytes under a clock

A fixed layout assigns values to physical allocations. A physical byte
shared by several live values counts once. Logical usage counts each value
separately. Events tied at a cut overlap. See [live storage](retention.md)
for symbolic cuts, capacity witnesses and per-pool measurements.

Run `cargo run --locked -p icosa-planning --example retention` to compare symbolic and
replayed peaks for a window of 1,024 values of 8 MiB each. Run
`cargo run --locked -p icosa-planning --example capacity` to [derive the stream lengths
that fit](retention.md#parametric-capacity) for different pool sizes.
