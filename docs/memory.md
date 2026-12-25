# Memory planning

| Question | API |
|---|---|
| How many bytes does a finite plan need? | `Memory::measure` |
| Can reordering the same events reduce the pool? | `Memory::schedule` |
| Which clock works across several input sizes? | `Objectives::best with Layout::Slots` |
| What stays live with a fixed layout? | [`Retention`](retention.md) |
| Can two writes safely share a cell? | [Storage proofs](storage-proofs.md) |

Run `cargo run --locked --example diagnose` to see how delaying four
reads raises peak storage from 128 MiB to 512 MiB. The [example](../examples/diagnose.rs)
models declared buffers and their last reads. It excludes allocator overhead.

## Schedule a finite input for memory

Measure the order you selected, or search for a smaller pool.

```rust
use icosa::schedule::memory::Memory;
use icosa::{Problem, Values};

let problem: Problem = "domain={A[i]:0<=i<8;B[i]:0<=i<8}
    read={A[i]->B[i]}".parse()?;
let memory = Memory::new().buffer("A", 128, ["read"]);
let plan = problem.linearize(&Values::new(), 16)?;
assert_eq!(memory.measure(&plan)?.peak_bytes(), 1024);

let out = memory.schedule(&problem, &Values::new(), 16)?;
assert_eq!(out.peak_bytes(), 128);
assert_eq!(out.capacities(), [128]);
# Ok::<(), icosa::Error>(())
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
Both analysis and scheduling return `Error::MemoryBudget` if no candidate fits.

Among the orders it tries, the scheduler prefers a lower peak and then
a smaller pool. It can trade parallelism for memory. A failed search
does not prove that the budget is infeasible. See the
[finite memory model](design.md#finite-memory-plans) and run
`cargo run --locked --example memory` for a comparison with affine schedules.

## Optimize intervening work and live bytes

```rust
use icosa::schedule::{objectives::{Layout, Machine, Objectives}, memory::Memory};
use icosa::{Problem, SharedOptions};

let problem: Problem = "domain=[N]->{P[i]:0<=i<N; R[i]:0<=i<N}
    read={P[i]->R[i]}
    near={P[i]~R[i]}".parse()?;
let context = "[N]->{[]:1<=N<=8}".parse()?;
let memory = Memory::new().buffer("P", 128, ["read"]).with_budget(128);
let model = Objectives {
    context, limit: 32, machine: Machine::Serial, layout: Layout::Slots(memory),
    costs: [("P".into(), 3)].into(), tiers: vec![],
};
let result = model.best(&problem, &SharedOptions::default(), None)?;
assert_eq!(result.summary.slots.unwrap().peak_bytes, 128);
assert_eq!(result.summary.gaps[&"near".into()].cost, 0);
# Ok::<(), icosa::Error>(())
```

For small problems, search for one shared clock across a bounded parameter
context. Every hard order holds globally. The measurements and memory cap
apply to the context only. Each instance costs one unit by default. Near
counts the work strictly between the endpoints, including within one tick.
With a memory model, minimize worst peak live bytes and reserved capacity
before the named goal tiers. The search tries statement permutations and
offsets under `SharedOptions::budget`. The
[tests](../tests/schedule/execution/mod.rs) cover both cases below.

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
alternates `P` and `R` and reuses one buffer. With 127 bytes it returns
`MemoryBudget`. That error concerns storage and says nothing about the order.

## Count live bytes under a clock

A fixed layout assigns values to physical allocations. A physical byte
shared by several live values counts once. Logical usage counts each value
separately. Events tied at a cut overlap. See [live storage](retention.md)
for symbolic cuts, capacity witnesses and per-pool measurements.

Run `cargo run --locked --example retention` to compare symbolic and
replayed peaks for a window of 1,024 values of 8 MiB each. Run
`cargo run --locked --example capacity` to [derive the stream lengths
that fit](retention.md#parametric-capacity) for different pool sizes.
