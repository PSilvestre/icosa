# Live storage under a clock

`Retention` measures which values and allocations are live under a clock
that the caller supplies. It answers three questions. How many bytes are
live at a symbolic cut? Does one fixed execution fit each pool at a given
binding? Which clock of a bounded family fits? Live sets and counts stay
symbolic. Only `check` and the search enumerate events.

A capacity check assumes the supplied layout. If two writes share a cell,
use [`Times::check_reuse`](storage-proofs.md#reuse-under-an-accepted-order) to check that each
reader sees the intended write. In the [one-cell example](../planning/tests/planning/lifetimes/check.rs),
both orders fit 64 bytes, but only one reads the first value before the
second write overwrites it.

Use `icosa_planning::retention` for layouts and measurements and
[`icosa_planning::objectives`](objectives.md) for bounded clock searches.
Every query returns `Result`. `Error::Invalid` reports malformed input.
`Error::Unsupported`, `Error::Limit`, `Error::Unbounded`, `Error::Cancelled`
and `Error::Deadline` propagate unchanged and never mean that a pool fits.

## Storage model

The [complete example](#complete-example) builds a storage model and uses it
for symbolic queries, a concrete peak check and a clock search.

`Storage` owns six inputs. Relations follow the data from left to right.

| Field | Meaning |
|---|---|
| `values` | Logical values such as `Activation[l,b]` |
| `acquires` | Event to value. A reservation or definition. |
| `holds` | Event to value. A completed read, a caller-supplied completion or a release. |
| `backing` | Value to allocation |
| `bytes` | Value or allocation to `[n]` |
| `pools` | Named sets of allocations with an optional capacity |

`Storage::prepare` rejects the following with `Error::Invalid`.

* `backing` is not single-valued or its domain differs from `values`.
* The range of `acquires` differs from `values`, or a value has more than
  one acquiring event.
* The range of `holds` is not a subset of `values`.
* `bytes` is not single-valued, misses a value or allocation, or is negative.
* Pools overlap, share a name or do not exactly partition the range of
  `backing`.
* The clock is not single-valued or its times use more than one tuple space.
* An input or the clock uses one of the cut parameters for the clock depth,
  `cut0` through `cut{depth-1}`. Other names such as `cut7` on a
  two-coordinate clock are ordinary parameters.
* A covered hold is earlier than the acquire of its value.

`bytes` and the clock may cover extra instances. The other inputs must
already be scoped to the instances and parameter context of interest.

One event can acquire several values, for example
`{ Fwd[l,b] -> Act[l,b]; Fwd[l,b] -> Stats[l,b] }`. Several values can
share one allocation, for example `{ ViewA[i] -> Block[i]; ViewB[i] -> Block[i] }`.
Sizes can be constant, parametric such as `[S] -> { T[i] -> [S] }`, or
piecewise for a short final tile. A product such as `B*S*H` is not affine.
Bind such parameters before building `bytes`.

A pending transfer is the caller's responsibility. Add its completion as a
hold, for example `{ SendDone[i] -> Block[i] }`. Add the destination
reservation as an acquire in the destination pool. Icosa infers nothing from
a wait.

`retention.depth()` is the arity of the time tuple. `retention.missing()`
returns one acquire or hold event without a clock time. While it is `Some`,
`live` returns `Error::Invalid`. `reserved` ignores the clock and
still works. `check` still works at bindings where every event has a time.

## Cuts

A value is live at cut `t` iff one of its acquires is at or before `t` and
one of its acquires or holds is at or after `t`. An allocation is live iff
the same holds for the events of any value it backs. Both comparisons are
inclusive, so a value released and a value defined by the same event
overlap at that event. A value with no holds is live only at its acquire.
An allocation stays live from its first acquire to its last acquire or hold,
including gaps between different values that share it.

A cut compares the first `depth` coordinates of the time tuple with the
parameters `cut0` to `cut{depth-1}`. `Retention::cut_parameters(depth)`
returns these names. Depth zero is only valid for a zero-arity clock.

`live` returns the live values and allocations as sets over the original
parameters and the cut. At `N = 4` and cut `(2, 0)`, `A[1]` still waits for
its hold at `(2, 1)` and `A[2]` was just acquired. `live.usage(pool)`
returns two counts. `physical` sums the bytes of live allocations in the pool. `logical` sums the bytes of live
values backed by that pool, so it counts each view of a shared block.

`Set::weighted(&weights)` is the generic
operation behind both counts. It sums a single-valued integer weight over a
set and knows nothing about schedules.

### Outer ticks and event cuts

The depth of a cut selects what counts as simultaneous.

* A full-depth cut on an injective clock lies at one event of a fixed serial
  order. Its count is exact for that order.
* A shorter prefix treats all events tied on that prefix as simultaneous. Its
  count bounds every execution that keeps the prefix order and runs the tied
  events in any order.
* A `Schedule` of the shared solver has a scalar outer tick. Its
  `map()?` gives the tick as the first coordinate, then the
  statement rank and the instance coordinates. Depth one counts by outer tick.
  The full depth orders events by tick, then rank, then coordinates.

Neither depth covers every legal execution of the original rules. Use
`storage.at(&schedule.map()?)` for the serial order of any
`Schedule`.

Cuts range over all integer tuples, not only event times. An allocation live
between events is still live at the next event, so the maximum over all cuts
equals the maximum over event cuts.

### Proving a bound on a region

Scope the inputs to a bounded parameter context, then compare
`usage.physical.maximum()?` with the capacity. The maximum includes
every parameter value and every cut. If it is at most the capacity, this
fixed order fits everywhere in the context. The example above proves 128
bytes for every `N` up to 64.

`retention.reserved(pool)?` sums the bytes of every allocation in
the pool regardless of lifetime. It does not use the clock, so a missing
event time does not block it. In the example it is `64 * N`. If it exceeds
the capacity, a layout that reserves all of them at once does not fit. It is
not a lower bound on the live peak.

## Parametric capacity

Use `storage.prepare()?.at(&clock)?` to separate layout
validation from clock validation. The preparation owns its inputs and can
be shared across clocks. Changing the layout or access facts requires a
new preparation.

The profile counts physical bytes once per pool. For a new capacity,
`fitting` finds the cuts that exceed it, projects away the cut parameters
and subtracts those bindings from the context. Each remaining binding
fits every pool at every cut. Missing context parameters remain free.
The peak includes a binding, a cut, the live allocation set and the
remaining hold events mapped to those allocations. The last two objects
remain symbolic even when they contain millions of points. An empty
context has no witness. A nonempty context with zero usage has a zero
peak and a witness inside the context.

`PiecewisePolynomial::above` constructs an exact integer threshold set
for sums of affine expressions and floors. Products of nonconstant
factors can have non-polyhedral level sets and return `Error::Unsupported`.
An exhausted or cancelled request never certifies a fit.
Use a request to bound the entire analysis across all pools and clocks.

### Independently releasable regions

`PreparedStorage::regions` takes acquisitions, holds, a relation from each
view to its physical units, a size map for the units and the pools. For
example, views of tiles 0–3 and 2–5 share two tiles. While both are in
use, six tiles are live physically and eight logically. If the first view
dies before the second starts, only the shared tiles remain live in the
gap. Each hold covers a whole view. Split partial accesses into the views
they actually touch. Use one opaque allocation for storage that must be
released as a whole.

### Symbolic schedule search

`Frontier::new(&problem, &storage, &family, &context)` checks each
shared-slope clock against the original rules and minimizes the vector
of per-pool peaks and active soft penalties. It keeps one schedule for each nondominated vector.
Every peak covers the whole supplied context. Separate pools may attain
their peaks at different times and bindings. The solver never enumerates
bindings or events. The strategy still limits candidate clocks.

`frontier.best(&[("device".into(), 2)])` ranks by summed excess above capacities
then by weighted preference tiers and finally by weighted peak bytes. Omitted weights default to one.
The second return value is the excess. A positive value rules out a fit
within this family and context only. Use `set_capacity` and `set_preference` to
reprice the frontier without another integer solve. A near penalty is
the largest absolute first-coordinate gap. Alignment costs one if any
pair misses. Empty rules cost zero. Each maximum can occur at a different
binding. Rank the family on a serial machine for work costs and memory-time. See the [capacity example](../planning/examples/capacity.rs).

## Checking one binding

`check` enumerates the events at one binding and sweeps them once in clock
order. Events tied on the first `depth` coordinates share a cut. It returns
one of three results.

* `Fits(peaks)` has one `Peak` per pool in caller order.
* `Exceeds(overrun)` reports the first pool in caller order whose physical
  peak exceeds its capacity.
* `MissingClock(point)` names an event without a time at this binding.

`Peak.cut` is the `Cut::Time` prefix of the earliest cut with the largest physical
peak. `Peak.logical` is measured at that cut. A pool without allocations at
the binding reports zero bytes and no cut. An `Overrun` holds the
peak, the capacity, the excess and the live allocations at the cut, largest
first. Each `Retained.holders` lists the remaining holds, at or after the
cut, of the values that the allocation backs. The allocation interval also
includes acquires, so an allocation kept live only by a later acquire of a
value without holds has no holders. This is evidence for one execution at
one binding.

## Searching a clock family

[`Objectives::rank`](objectives.md) takes a shared-slope family as a candidate.
On a serial machine it replays every binding of the context for each clock.
It ranks by the total excess of each pool's worst physical peak over its
capacity, then by the tiers. `Metric::MemoryTime` sums the bytes of each
allocation times the cost units from the start of its first acquire to the
end of its last acquire or hold.

`serial.peaks` of an assessment has one peak per pool, at the worst binding of
that pool. Its `Cut::Ordinal` counts every instance of the serial order from
zero. Two instances in the same outer tick get different ordinals, so the
replay never treats them as simultaneous. A pool without allocations has no cut.

* A winner satisfies every hard rule for all parameter values. Its pools fit
  on every binding of the context.
* Without a winner, every clock of the family exceeds some capacity on the
  context. `Ranking::best` gives the closest one and its violations. Other
  families or legal orders may still fit.
* `Error::Limit` from `SharedOptions::budget`, the point limit or the active
  `Request` leaves the question open.

Each candidate must place every acquire before its holds from other events.
Otherwise the search returns `Error::Invalid`.

## Guarantees

| Result | Conclusion |
|---|---|
| `usage` at full depth on an injective clock | Exact live bytes of that serial order at every cut in scope |
| `usage` at a shorter depth | An upper bound for executions that keep the prefix order |
| `maximum` of `physical` at most the capacity | The order fits on the scoped parameter region |
| `check` returns `Fits` or `Exceeds` | That execution at that binding |
| `reserved` above the capacity | Reserving every allocation at once does not fit |
| `Ranking::winner` is present | That schedule fits on every binding of the context |
| `Ranking::winner` is absent for one family | No clock of the searched family fits on the context |
| `Unsupported`, `Limit`, `Unbounded`, `Cancelled` or `Deadline` | No conclusion |

## Limits

The active `Request` bounds the work of `usage`, `reserved` and `weighted`. A maximum over unbounded
parameters can fail with `Error::Unbounded` or `Error::Unsupported`. `check`
and a serial machine cap enumerated points per binding with `limit` and
charge `Work::MemoryEvent` for each event they sweep. Their byte totals
and memory-time use checked `u128` arithmetic. An overflow returns
`Error::Invalid`. Symbolic counts use unbounded integers.

The model assumes that the caller resolved aliases, backing allocations and
transfer completions. It excludes allocator overhead, fragmentation and
alignment. Use [finite slot planning](memory.md#schedule-a-finite-input-for-memory)
to assign buffers. See [storage proofs](storage-proofs.md) for
order, reuse and donation checks under the same assumptions.

## Complete example

```rust
use icosa_planning::retention::{Pool, Storage};
use icosa::{Int, Relation, Set, Values};

let clock: Relation = "{ P[i] -> [i, 0]; R[i] -> [i + 1, 1] }".parse()?;
let values: Set = "[N] -> { A[i] : 0 <= i < N <= 64 }".parse()?;
let acquires: Relation = "[N] -> { P[i] -> A[i] : 0 <= i < N <= 64 }".parse()?;
let holds: Relation = "[N] -> { R[i] -> A[i] : 0 <= i < N <= 64 }".parse()?;
let backing: Relation = "[N] -> { A[i] -> Buf[i] : 0 <= i < N <= 64 }".parse()?;
let bytes: Relation = "{ A[i] -> [64]; Buf[i] -> [64] }".parse()?;
let buffers: Set = "[N] -> { Buf[i] : 0 <= i < N <= 64 }".parse()?;
let pools = vec![Pool { name: "device".into(), allocations: buffers, capacity: Some(128) }];
let storage = Storage { values, acquires, holds, backing, bytes, pools }.prepare()?;
let retention = storage.at(&clock)?;

// Live allocations at a cut
let live = retention.live(2)?;
let usage = live.usage("device")?;
let at = Values::from([
    ("N".into(), Int::from(4)),
    ("cut0".into(), Int::from(2)),
    ("cut1".into(), Int::from(0)),
]);
assert_eq!(live.allocations.count(&at)?, Int::from(2));
assert_eq!(usage.physical.evaluate(&at)?, Int::from(128));
assert_eq!(usage.physical.maximum()?, Int::from(128));
assert_eq!(retention.reserved("device")?.evaluate(&at)?, Int::from(256));

// Bindings that fit
let context = "[N] -> { [] : 1 <= N <= 64 }".parse()?;
let mut profile = retention.profile(&context, 2)?;
let peak = profile.peak("device")?.unwrap();
assert_eq!(peak.bytes, Int::from(128));
assert!(profile.fitting()?.is_equal(&context)?);
profile.set_capacity("device", Some(64))?;
assert!(profile.fitting()?.is_equal(&"[N] -> { [] : N = 1 }".parse()?)?);

// Peak at one binding
use icosa_planning::retention::{Cut, RetentionCheck};

let params = Values::from([("N".into(), Int::from(4))]);
let RetentionCheck::Fits(peaks) = retention.check(&params, 2, 1_000)? else {
    unreachable!()
};
assert_eq!(peaks[0].physical, 128);
assert_eq!(peaks[0].cut, Some(Cut::Time(vec![1.into(), 0.into()])));

// Search for a clock
use icosa_planning::objectives::{Candidate, Cost, Machine, Metric, Objectives, Source, Tier};
use icosa::{Problem, schedule::SharedOptions};

let problem: Problem = "domain=[N]->{P[i]:0<=i<N; R[i]:0<=i<N}
    read={P[i]->R[i]}".parse()?;
let model = Objectives {
    context: "[N]->{[]:1<=N<=8}".parse()?,
    machine: Machine::Serial { limit: 64, costs: [("P".into(), 3)].into(), slots: None },
    storage: Some(storage),
    tiers: vec![Tier::Worst(Cost::Metric(Metric::MemoryTime))],
};
let family = Source::Family(SharedOptions::default());
let ranking = model.rank(&problem, &[Candidate { name: "all".into(), source: family }])?;
assert!(ranking.winner.is_some());
# Ok::<(), icosa::Error>(())
```
