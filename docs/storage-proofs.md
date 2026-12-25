# Storage proofs with an external schedule

An order check asks whether two events always run in the required
sequence. A storage proof asks whether **every** order needed to share
memory holds under the accepted schedule.

| Question | Use |
|---|---|
| Must one event precede another? | [Check a strict order and inspect a witness](#guaranteed-order) |
| Can successive writes share a cell? | [Check a proposed layout](#reuse-under-an-accepted-order) |
| Who must finish before an update? | [Derive last-reader orders](#last-use-and-donation) |
| Can this port donate its input buffer? | [Index the readers and check candidates](#prepared-donations) |

First [check the external schedule](scheduling.md#check-an-external-schedule)
against the original scoped rules. `Times` only holds an order. A `Schedule` is
already checked and gives its order with `times()`.
Establish the [data and lifecycle assumptions](#assumed-semantics).
A proof covers the supplied accesses. Missing a reader can make an
unsafe overwrite appear safe.

The types on this page live in `icosa::schedule`. Every check returns
`Result`. `Error::Invalid` reports malformed input. Solver errors such as
`Error::Limit` propagate unchanged and never become a proof.

## Guaranteed order

```rust
use icosa::schedule::{Fork, OrderFailure, Times};

fn main() -> icosa::Result<()> {
    let clock = "{ A[i] -> [i,0]; B[i] -> [i,1] }".parse()?;
    let children = vec![vec!["A".into()], vec!["B".into()]];
    let fork = Fork { depth: 1, unordered: true, children };
    let order = Times::from_maps([&clock])?.forked(&[fork])?;
    let required = "{ B[0] -> A[1] }".parse()?;
    assert!(order.guarantees(&required)?);
    let tied = "{ A[0] -> B[0] }".parse()?;
    let failure = order.counterexample(&tied)?.expect("same prefix");
    assert_eq!(failure.reason, OrderFailure::Unordered);
    Ok(())
}
```

`Times::from_maps` reads one or more single-valued clocks. All times share one
tuple space and compare in lexicographic order. Equal times give no order.
Several maps can give times to one statement if they agree wherever they
overlap. Restrict the clocks to the scheduled instances and the active
parameter context first. Icosa does not scope them.

A `Fork` separates groups of statements after the first `depth` clock
coordinates. With `unordered`, instances of different children that agree on
those coordinates may run in either order. Here `B[0]` precedes `A[1]`
across steps. The second clock coordinate orders `A[0]` and `B[0]` in one
execution, but the fork permits both orders.

- A fork needs at least two nonempty children, and each name must select one
  space. Depth zero is valid.
- Forks at the same depth nest in list order, the first outermost.
- The prefix of a fork is the leading part of the clock. If your prefix is
  another tuple, put its coordinates first in the clock.
- A statement that no child names is an error if it can tie with the children
  at `depth`.
- Unordered groups that overlap without nesting have no `Times`. Give all
  ordered pairs to [`Problem::check_order`](scheduling.md#check-an-external-schedule)
  instead.

`guarantees` succeeds for an empty request. For every other request,
`counterexample` returns `None` on success or an `OrderWitness`: the pair,
its parameter values and one of three reasons. Its `rule` is `None`, since
the relation has no name.

| `OrderFailure` | What to check |
|---|---|
| `MissingClock` | Both endpoints need a timestamp. Missing coverage makes `guarantees` false. `Schedule::guarantees` rejects pairs outside the domain as errors. |
| `Reversed` | The later instance has the earlier time, or both ends are one instance. |
| `Unordered` | The two instances have equal times, or an unordered fork separates them. |

## Reuse under an accepted order

A write occurs every three ticks. The read finishes four ticks after
its write and the cleanup releases the value one tick later. One cell
is overwritten too early. Two cells move the next overwrite to tick 6.

```rust
use icosa::{Relation, Set, schedule::{Reuse, ReuseCheck, Times}};

fn main() -> icosa::Result<()> {
    let clock = "{ W[t] -> [3t] : 0 <= t < 4;
        R[t] -> [3t+4] : 0 <= t < 4; F[t] -> [3t+5] : 0 <= t < 4 }".parse()?;
    let order = Times::from_maps([&clock])?;
    let writes: Set = "{ W[t] : 0 <= t < 4 }".parse()?;
    let reads: Relation = "{ R[t] -> W[t] : 0 <= t < 4 }".parse()?;
    let release: Relation = "{ F[t] -> W[t] : 0 <= t < 4 }".parse()?;
    let one: Relation = "{ W[t] -> M[0] : 0 <= t < 4 }".parse()?;
    let two: Relation = "{ W[t] -> M[t % 2] : 0 <= t < 4 }".parse()?;
    let reuse = Reuse {
        writes: &writes,
        cells: &one,
        reads: &reads,
        in_place: &Relation::default(),
        cleanups: &[(7, release)],
    };
    let ReuseCheck::ReadConflict(pair) = order.check_reuse(&reuse)? else {
        panic!("one cell must fail");
    };
    println!("{} must finish before {}", pair.before, pair.after);
    let ring = Reuse { cells: &two, ..reuse };
    let check = order.check_reuse(&ring)?;
    assert!(matches!(check, ReuseCheck::Safe { cleanups } if cleanups == [7]));
    Ok(())
}
```

`cells` maps each write to one cell. Its domain must equal `writes`.
`reads` maps read instances to the writes whose values they consume.
`in_place` is a subset of `reads`. Each cleanup maps occurrences to the
writes whose cells they release. Cleanup IDs must be unique and every read
or cleanup target must be in `writes`.

`cells.then(&cells.reverse())?` pairs writes to the same cell.
For each such pair, Icosa checks which write occurs first. The result
of `check_reuse` is one of the following.

* `MissingClock` if the clock does not cover `writes`.
* `UnorderedWrites` with a witness if two distinct writes share a cell
  without a guaranteed order.
* `ReadConflict` with a witness if a read is not guaranteed before every
  later overwrite of the value it consumes. An `in_place` pair exempts
  only the overwrite by the same instance. Other later overwrites still
  need proof. A self pair not listed in `in_place` remains a conflict.
* `Safe` otherwise, with the IDs of eligible cleanups in caller order.

A cleanup is eligible iff it is guaranteed before every later overwrite of
the cells it releases. Cleanups get no exemption, even at the same
instance. An ineligible cleanup only drops its own ID. It never rejects
the layout.

Before scheduling, `reuse.required_orders(&cell_order)?` derives the orders
that a schedule must guarantee for a chosen write order within each cell.
`cell_order` must be strict, total and transitive within each cell. Missing or cyclic pairs give `Error::Invalid`.
The result contains writer orders and read-before-overwrite orders. If every
shared cell holds finitely many writes for each parameter valuation, it
contains only obligations between immediate successors. Otherwise it keeps
every later pair. An infinite block of writes may have no final
predecessor, so pruning it to immediate successors could give a false
proof. Pass the derived orders to `order.guarantees` or to a scheduler as
hard rules.

## Last use and donation

```rust
use icosa::schedule::last_reader_orders;

fn main() -> icosa::Result<()> {
    let candidate = "{ Update[0] -> Block[0] }".parse()?;
    let competing = "{ ViewRead[1] -> Block[0]; SendDone[2] -> Block[0] }".parse()?;
    let versions = "{ Block[0] }".parse()?;
    let required = last_reader_orders(&candidate, &competing, &versions)?;
    let expected = "{ ViewRead[1] -> Update[0]; SendDone[2] -> Update[0] }".parse()?;
    assert!(required.is_equal(&expected)?);
    Ok(())
}
```

`candidate` maps the proposed final reader to physical versions. It must
be single-valued and injective and cover exactly `versions`. `competing`
lists every other use of those versions and excludes only the exact
candidate access. The result is `competing.then(&candidate.reverse())?`.
Both the view and the send must finish before the update. A second
access by the same instance creates a self-pair that no strict order can
satisfy. Add the orders as hard rules or check them against the accepted
schedule with `Times::guarantees`.

When the candidate itself defines the versions, pass `candidate.range()`.
To test several candidates, use `StorageAnalysis::donation`, which returns
`None` for a multivalued or noninjective one.

## Prepared donations

Build one index for all candidate ports, aliases and completion events.
Each relation maps reader instances to the physical versions they use.
Name a version by backing storage and generation. A reusable cell number
alone cannot distinguish successive values in a circular buffer.

```rust
use icosa::schedule::{DonationCheck, StorageAnalysis, Times};

fn main() -> icosa::Result<()> {
    let update = "{ Update[0] -> Block[0] }".parse()?;
    let view = "{ ViewRead[1] -> Block[0] }".parse()?;
    let done = "{ SendDone[2] -> Block[0] }".parse()?;
    let inventory = StorageAnalysis::from_reads([(0, &update), (1, &view), (2, &done)])?;
    let donation = inventory.donation(0)?.expect("one-to-one update");

    let direct = "{ ViewRead[1] -> Update[0] }".parse()?;
    let extra = donation.required_orders(&direct)?;
    assert!(extra.is_equal(&"{ SendDone[2] -> Update[0] }".parse()?)?);

    let clock = "{ ViewRead[1] -> [0]; SendDone[2] -> [1]; Update[0] -> [2] }".parse()?;
    let partial = "{ Update[0] -> [2] }".parse()?;
    let partial = Times::from_maps([&partial])?;
    assert_eq!(donation.check(&partial)?, DonationCheck::MissingClock);

    let accepted = Times::from_maps([&clock])?;
    assert_eq!(donation.check(&accepted)?, DonationCheck::Safe);
    Ok(())
}
```

The existing dependency covers the view. Add the remaining order before
scheduling if you select this candidate. After scheduling, verify the
whole proof, including the view, against the accepted schedule.

Use a globally unique ID per reader port. Combine the guarded alternatives
of that port before indexing. A second port with identical coordinates
still competes. Use `StorageAnalysis::new(&versions, reads)` to check all
accesses against an independent inventory. A candidate may touch a subset
of it. Both constructors borrow the relations. Rebuild the index after a
change to accesses, aliasing or completion events.

The index visits only ports naming a version space touched by the candidate.
After excluding the selected port, identical reads contribute one order.
Composition matches the actual version coordinates and guards. Empty,
multivalued and noninjective candidates return `Ok(None)`. A missing ID
is invalid. Solver limits, cancellation and deadlines remain errors.

`required_orders` subtracts only the supplied pairs. It infers no
transitive edges. With an empty relation it yields every obligation.
Even a candidate without competitors needs a clock. Keep the unordered
forks when you build the accepted `Times`. An accepted proof covers
one candidate. The caller enforces output exclusivity and backend rules.

## Assumed semantics

These checks assume that the original data and lifecycle dependencies
already hold. A read follows the write it consumes, and a cleanup follows
the uses of the value it releases. The caller resolves aliases, backing
allocations and transfer completions. Incomplete alias information must
produce an unknown result in the caller, not a reuse or donation query.
Within one instruction, only explicitly listed `in_place` reads complete
before that instruction's write. Cleanups have no such guarantee.

## Use from a compiler

Reuse the reader inventory across candidates and one `Times`
across checks on the same schedule. Check layout safety separately from
donation. Compare decisions, eligible cleanup IDs and selected layouts
against an independent implementation. Two solvers can report different
valid witnesses.

## Fixtures

[Order cases](proofs/order.tsv) use one header and tab-separated fields.
`clock` and `prefix` are union maps. In `children`, a comma groups
statements in the same child and a vertical bar separates children.
A dash means no fork. Otherwise the fork is unordered and its depth is the
number of coordinates in `prefix`. Each fixture has at most one fork.
In `mixed_children`, only the pair crossing children needs the
prefix check. In `missing_target`, dropping an unmapped pair during
composition would give a spurious proof.

[Reuse cases](proofs/reuse.tsv) have a serial clock except where two
writes tie. `W` in the clock defines the required writer domain. A dash
means no accesses of that kind. `in_place` lists eligible read-to-old-write
pairs. It permits skipping only the resulting obligation from an event to
itself. A later overwrite by a different event still requires proof.
`cleanup` relates each `F[id]` to the old value it releases. The expected
release IDs are comma-separated, with a dash for none. For a rejected
layout, ignore release IDs. A cleanup after an overwrite cannot release
the new contents.

The two window cases differ only in capacity. They use five writer
instances and a delayed reader of version zero. A four-cell ring
overwrites that value at tick 8 before the read at tick 9. Five cells
keep the value available. Neither backend should need a slot search to
answer this single-candidate question.

## Verification boundary

Run `just test` to check the hand-derived fixtures in
[order tests](../tests/schedule/prepared.rs) and
[storage tests](../tests/schedule/storage.rs). Validate a compiler
integration separately on its own inputs, including nested forks,
remapped parameters, aliases and completion events. Cancellation or an
exhausted budget leaves the proof undecided.
