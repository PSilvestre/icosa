# Runtime bounds and conditional work

A compiler can know where an operation **could** run long before it knows whether a particular instance **will** run. Icosa can check what stays valid across that gap.

## Run the decode example

`cargo run --locked --example decode` runs two lanes that stop on different
tokens. The length `T` has no upper bound.

```text
domain = [T,b] -> { Decode[t,b] : 0<=t<T; Release[T,b] : T>=1 }
state = [b] -> { Decode[t,b] -> Decode[t+1,b] }
lifetime = [T,b] -> { Decode[T-1,b] -> Release[T,b] }
```

The [caller](../examples/decode/main.rs) owns the stop predicate. The
[lane adapter](../examples/decode/lane.rs) compares prefixes for T and T+1,
includes the stopping token and runs cleanup at the actual length. It
assumes independent lanes. Each query has a point limit.

`Schedule::instances_at(&times)` selects the instances whose **first level** lies
in a set of times, and `plan_at(&times, &params, limit)` lists a finite
selection. For example, `[T] -> { [t] : t >= T }` selects instances at or after
T. Use `Set::substitute` to replace a parameter with an affine expression.

To stop generated loops at run time, lower with
[`Split::Whole`](scheduling.md#generate-rust-loops). It keeps one loop per level.
`Split::Ordered` can cut the outer loop into several. Generated Rust reads
every parameter before the first call, so the bound `T` needs a value first.

## Where the idea comes from

Benabderrahmane, Pouchet, Cohen and Bastoul, [*The Polyhedral Model Is More Widely Applicable Than You Think*](https://icps.u-strasbg.fr/~bastoul/research/papers/BPCB10-CC.pdf) (CC 2010, [HAL record and PDF](https://inria.hal.science/inria-00551087/file/BPCB10-CC.pdf)), separate two forms of dynamic control.

- A **control predicate** guards an instance. A false value today says nothing about the next iteration.
- An **exit predicate** ends an invocation of a loop. Once it fires, later body instances of that invocation are absent.

Sections 2 and 3 represent possible iterations with an affine domain. Predicate evaluations become statements that read data and produce values. Guarded statements read those values. Conventional scheduling can then operate on conservative dependences. During lowering the compiler reconstructs conditional execution and loop exits. The paper's virtual upper bound helps order unbounded loops during transformation. It is removed in code generation and supplies no proof of termination.

This distinction matters for flow analysis. Ordering every possible conflict conservatively can be safe. Treating every conditional write as a definite overwrite can lose a real reaching definition. Icosa already distinguishes optional and definite writers in [Flow](../src/algebra/flow.rs). Correlations between guards supply additional information.

## Potential, executed and live work

Consider a batch of independently stopping sequences. Let `done[b,t]` be true for the first time at step 3 in row b. If the stopping step counts, the length is 4. Even a one-step pulse fixes that length permanently. Other rows can continue. A state with an initial value and one update per step can have a final observation at index 4, although there is no body instance at 4.

In mathematical notation the body is `Decode[b,t]` for `0 <= t < T(b)`. A single scalar parameter T models one fixed row or a shared length. An arbitrary table of runtime lengths is outside ordinary Presburger arithmetic. A bound description needs a key, an ordered step, a predicate producer and a convention for whether the stopping step counts. A nested invocation needs every coordinate that distinguishes its key.

A device may have observed a stop that a polling loop has not yet seen. Reading a length as a loop limit can have different requirements from using it as data, selecting the last element or freeing a buffer. Keep three domains distinct for a body with speculative execution.

| Domain | Meaning |
|---|---|
| Potential | Instances the compiler plans for, possibly up to a capacity |
| Executed | Instances physically evaluated for a particular run |
| Live | Instances required by that run's semantics |

The desired inclusion is `live ⊆ executed ⊆ potential`. This alone cannot justify extra reads, writes, transfers, reductions or frees. A caller must also establish that extra work is safe and cannot change observable results. In particular, storage might still be read after its last **live** use.

## Checks

The [decode example](../examples/decode/lane.rs) compares prefixes at adjacent lengths and emits a final tail. It assumes independent lanes and chooses the stopping convention.

The questions below need only [`Set`](../src/algebra.rs), `Relation`, [`Closure`](../src/algebra/closure.rs) and [`Flow`](../src/algebra/flow.rs). The [public API tests](../tests/algebra/dynamic.rs) state each of them as a function of a few lines.

### First matching steps

Take a set of required keys and a relation `matches` from keys to integer steps where a condition holds. Each key uses the earliest match, even if the condition becomes false again. The condition may encode observed matches or a sufficient stopping condition. In the latter case the answer bounds the actual stop from above.

```rust
# use icosa::{Relation, Set};
# let required: Set = "{ K[0]; K[1] }".parse()?;
# let matches: Relation = "{ K[i] -> [t] : t >= i }".parse()?;
let first = matches.restrict_domain(&required)?.lex_min()?;
let missing = required.difference(&first.graph().domain()?)?;
let all: Set = "{ [] }".parse()?;
let complete = all.difference(&all.product(&missing)?.domain()?)?;
let latest = complete.product(&first.graph().range()?)?.last()?;
# Ok::<(), icosa::Error>(())
```

`first` retains the individual stops. `latest` maps `[]` to their maximum separately for each parameter assignment. It has no value for an empty batch, a batch with a missing key or an unbounded set of first steps. Every match must target the same one-dimensional step space, since `last` compares steps only within one space. Inspect `missing.sample()?` for a counterexample to coverage. A nonempty key fiber with no minimum returns `Error::Unbounded`. Solver errors propagate. With zero-based steps and an inclusive stop, add one to the step for capacity.

### Delayed bounds and reads

Compare an actual bound T with a delayed upper bound U under a shared parameter context. U must be a name that the domain does not use.

```rust
# use icosa::{Affine, Set};
# let context: Set = "[T] -> { [] : T >= 0 }".parse()?;
# let domain: Set = "[T] -> { S[t] : 0 <= t < T }".parse()?;
# let prefix = domain.clone();
let scope = "[T,U] -> { [] : U >= T }".parse::<Set>()?.assuming(&context)?;
let later = domain.substitute("T".into(), &Affine::parameter("U".into()))?;
let lost = domain.assuming(&scope)?.difference(&later)?;
let added = later.assuming(&scope)?.difference(&domain)?;
let early = lost.union(&added).intersection(&prefix)?;
# Ok::<(), icosa::Error>(())
```

An empty `lost` proves coverage. The prefix is unchanged exactly when `early` is empty. A nonempty difference yields a witness with coordinates and parameter values via `Set::sample`.

| Domain condition for zero-based t | Delayed result |
|---|---|
| `t < T` | Covers every required point and agrees below T |
| `t = T - 1` | Loses t = 0 when T = 1 and U = 2 |
| `t < T and t % 4 = 0` | Preserves the selected prefix |
| `t < T and (T - t) % 4 = 0` | Loses t = 0 when T = 4 and U = 5 |
| `t < T and T >= 3` | Covers the actual domain but adds t = 0 inside the prefix when T = 1 and U = 3 |

For reads, take the access pairs `reads.wrap()?` as the domain. A reader `Last[]` may exist for both bounds while its address changes from `Cell[T-1]` to `Cell[U-1]`. The two differences expose the old and new pairs. A schedule depending on T can also change the order of an unchanged set of instances. Its order and the availability of every value must be checked separately.

### Conditional dependences

For opaque conditions, map each guarded instance to the one Boolean key that decides it, with one relation per polarity. For example, `when_true` holds `A[i,j] -> P[i]` and `when_false` holds `B[k] -> P[k]`. The pair is impossible when i = k. It can remain possible when i differs from k. A predicate that can change over time needs a version or time coordinate in its key.

```rust
# use icosa::{Relation, algebra::Flow};
# let when_true: Relation = "{ A[0] -> P[0] }".parse()?;
# let when_false: Relation = "{ B[0] -> P[0] }".parse()?;
# let edges = "{ A[0] -> B[0] }".parse::<Relation>()?;
let opposite = when_true.then(&when_false.reverse())?;
let possible = edges.difference(&opposite.union(&opposite.reverse()))?;
# Ok::<(), icosa::Error>(())
```

Both maps must be single-valued with disjoint domains, and no unconditional instance may be in either domain. Otherwise one key does not decide every instance.

For additional caller-proved facts replace `when_true` in the first line by `when_true.union(&when_true.then(&facts)?)`. For example, `[N] -> { P[i] -> Q[i+1] : 0 <= i < N }` excludes a positive P at i paired with a negative Q at i+1 in either edge direction, only inside the guard. Positive Q and negative P can still coexist. For indirect facts use a proved transitive closure. If `Closure::try_exact` returns `None`, direct facts remain usable. The library cannot validate the caller's assumptions about opaque predicates.

### Predicate availability

Both polarities need to read the predicate before deciding whether to run. Keep these reads even when pruning impossible pairs of body operations. For finite event sets per parameter assignment, use the partial-order flow analysis.

```rust
# use icosa::{Relation, algebra::Flow};
# let when_true: Relation = "{ A[0] -> P[0] }".parse()?;
# let when_false: Relation = "{ B[0] -> P[0] }".parse()?;
# let definite = "{ Publish[] -> P[0] }".parse()?;
# let optional = Relation::default();
# let kills = Relation::default();
# let before = "{ Publish[] -> A[0]; Publish[] -> B[0] }".parse()?;
let reads = when_true.union(&when_false);
let flow = Flow::partial(&reads, &definite, &optional, &kills, &before)?;
let at_risk = flow.may_no_source.sample()?;
# Ok::<(), icosa::Error>(())
```

The publication maps go from publishing instances to Boolean keys. Supply the full strict order including transitive pairs, with the guarded instances placed at their decision times. `no_source` identifies reads without any possible earlier publication. `may_no_source` also catches unordered or optional publication that could leave a decision without a value. Use a distinct key for each logical version. This checks availability under the supplied order. Progress and the correctness of the values need separate proofs.

### Causality and progress

An acyclic schedule can still put infinitely many operations before one required event. Treat these as separate questions.

1. Does the proposed order guarantee every hard dependence, including producer-before-use and publication-before-read?
2. For fixed parameters, can every event occur after finitely many earlier events?

```rust
use icosa::{Problem, Relation};

let problem: Problem = "domain = { Work[i] : i >= 0; Wait[] }
    next = { Work[i] -> Work[i+1] }
    ready = { Work[0] -> Wait[] }".parse()?;
let order: Relation = "[N] -> { Work[i] -> Work[j] : 0 <= i < j;
    Work[i] -> Wait[] : i >= 0 and (i <= N or N < 0) }".parse()?;
problem.check_order(&order)?;
let blocked = order.reverse().infinite_fibers()?;
assert!(blocked.is_equal(&"[N] -> { Wait[] : N < 0 }".parse()?)?);
# Ok::<(), icosa::Error>(())
```

`Problem::check_order` accepts a full strict partial order such as `Schedule::order(None)`. It rejects out-of-domain pairs, self-edges and missing transitive pairs. Supply every named hard rule, including those for deciding guards. An unordered or reversed requirement returns a named violation with the offending instances and parameters. Failure of one order does not establish that the requirements form a cycle. Solver limits leave the answer undecided.

For N ≥ 0 the wait has N+1 required predecessors. No uniform bound across N is necessary. For N < 0 the wait cannot occur at any finite position. Each worker event still has a finite past. Use `blocked.sample()?` for a witness. For an already checked order the progress query can run independently.

For countable events, a strict partial order admits a serialization reaching every event in finite time exactly when each event has finitely many predecessors. Enumerate the events and, at each turn, emit the next event's remaining finite past in topological order and then the event itself if still pending. A particular unfair executor could still starve an event. Apply the query to the actual serialization when its extra tie-breaks matter. The result assumes the supplied event set, including which guarded instances execute, and does not prove that an external producer eventually publishes.

`Relation::infinite_fibers` holds parameters and source coordinates fixed. Each basic piece needs a recession direction that moves a visible output. Existential variables may move along with it. Scaling an integer direction by the residue periods preserves congruences. Disequalities remove at most finitely many points along a moving direction from a feasible start. Projecting the original piece keeps exactly the source keys with such a start, including all parameter guards.

### Speculative values reaching live reads or effects

First check `live ⊆ executed ⊆ potential`.
Start with `extra = executed.difference(&live)?` as the speculative sources.
Include any other invalid values, such as a live operation's result computed
with a stale bound. Supply a producer-to-consumer relation for the whole run
and the live reads and observable effects as `seen`. Keep lane and version
coordinates in the node identities. A path may cross lanes or pass through
a live node.

```rust
# use icosa::{Relation, Set, algebra::Closure};
# fn check(flow: Relation, budget: usize, extra: Set, seen: Set) -> icosa::Result<Option<Relation>> {
let Some(paths) = Closure::try_exact(&flow, budget)? else { return Ok(None) };
let reached = extra.identity()?.union(&paths.restrict_domain(&extra)?);
let leaks = reached.restrict_range(&seen)?;
# Ok(Some(leaks))
# }
# let leaks = check("{ A[] -> B[] }".parse()?, 1000, "{ A[] }".parse()?, "{ B[] }".parse()?)?;
# assert!(!leaks.unwrap().is_empty()?);
# Ok::<(), icosa::Error>(())
```

The run is isolated from the supplied observations when `leaks` is empty.
For example, two lanes stop on one-step pulses at ticks 1 and 3. Each
update at tick t produces state t+1. Running both lanes for four ticks
produces the extra states 3 and 4 in lane zero. Cleanup must read state 2
there and state 4 in lane one. Reading both states at index 4 instead gives
the witness `State[0,4] -> Cleanup[0]`. `leaks.sample()?` returns a source,
an observation and a parameter assignment. The identity makes a speculative
write that is itself an effect reach itself without a flow edge.

An exhausted closure budget gives `None`, which proves nothing. Request limits
and solver errors propagate. An empty result proves isolation only for the
supplied model. Include all possible data and control transfers, aliases and
storage reuse. Omit a masked contribution only when the mask is guaranteed.
Conservative edges can yield paths that never occur together. Check address
validity, storage lifetime and coverage separately.

## What the caller still has to prove

- The runtime evaluates the stop condition on every step until it fires. A
  bound on matching steps does not show that execution reaches them.
- Facts about opaque predicates hold. The library cannot check them.
- The supplied flow covers masked values, aliases and reused storage.
- The actual executor follows the checked order and starves no event.

Unknown Boolean values live outside `Set` and `Relation`, which stay exact.
A budget failure is never a proof.
