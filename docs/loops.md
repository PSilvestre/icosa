# Generate loops

`Schedule::lower` turns a checked schedule into nested loops. A `Shape` controls
their form. It never changes the order of the instances. Python has the same requests as
methods of `ic.Shape`, such as `Schedule.loop_tree(shape=ic.Shape().need(ic.Loops.at(1), "fixed"))`.

```rust
use icosa::{Edit, Problem, Set, Solver, Values, schedule::{Shape, rust}};

fn main() -> icosa::Result<()> {
    let problem: Problem = "domain=[N]->{S[i,j]:0<=i<N and 0<=j<N}
        deps={S[i,j]->S[i,j+1];S[i,j]->S[i+1,j-1]}".parse()?;
    let schedule = problem.solve(&Solver::default())?;
    let tiled = schedule.edit(&[Edit::Tile { path: vec![], sizes: vec![8, 4] }])?;
    let symbolic = rust(&tiled.lower(&Set::universe(), &Shape::default())?)?;
    assert_eq!(symbolic, tiled.rust()?);
    let known = Values::from([("N".into(), 64.into())]);
    let fixed = tiled.lower(&Set::from(&known), &Shape::default())?;
    assert!(rust(&fixed)?.contains("fn run"));
    Ok(())
}
```

The loops visit every instance once, in the order of `map`.

## Facts about parameters

The first argument of `lower` is a set without coordinates. The loops hold for its parameters
only.

| Context | Effect |
|---|---|
| `Set::universe()` | No facts. |
| `Set::from(&values)` | Each parameter becomes its value. |
| `"[N] -> { : N % 4 = 0 and N > 0 }"` | Tests that follow from the facts go. The generated function checks the facts first and returns an error if they do not hold. |

## Control the form

A request selects loops and says what becomes of them.

```rust
use icosa::schedule::{Form, Loops, Need, Shape};
use icosa::{Edit, Problem, Set, Solver};

fn main() -> icosa::Result<()> {
    let problem: Problem = "domain = [N] -> { S[i] : 0 <= i < N }".parse()?;
    let schedule = problem.solve(&Solver::default())?;
    let tiled = schedule.edit(&[Edit::Tile { path: vec![], sizes: vec![32] }])?;
    let full = tiled.whole(1)?;
    let inner = Loops::at(1).within(full.clone());
    let shape = Shape::default()
        .cut(full)
        .form(inner.clone(), Form::Unroll { by: 4, aligned: false })
        .need(inner, Need::Fixed);
    let nodes = tiled.lower(&Set::universe(), &shape)?;
    let text = "\
for t0 in [0, floor(($N - 32) / 32)]:
    for t4 in [0, 7]:
        x0 = 32 * t0 + 4 * t4
        emit S[x0]
        x0 = 32 * t0 + 4 * t4 + 1
        emit S[x0]
        x0 = 32 * t0 + 4 * t4 + 2
        emit S[x0]
        x0 = 32 * t0 + 4 * t4 + 3
        emit S[x0]";
    assert_eq!(nodes[0].to_string(), text);
    Ok(())
}
```

`whole(1)` is the set of tiles that have all 32 points. The cut gives them loops of
their own, where the inner loop runs 8 blocks of 4 iterations. The last, partial tile
gets another loop. `Need::Fixed` proves the constant count.

The same in Python:

```python
import icosa as ic

problem = ic.Problem(ic.Set("[N] -> { S[i] : 0 <= i < N }"), [])
tiled = problem.solve().edit([ic.Edit.tile([32])])
full = tiled.whole(1)
inner = ic.Loops.at(1).within(full)
shape = ic.Shape().cut(full).form(inner, ic.Form.unroll(4)).need(inner, "fixed")
text = tiled.loops(shape=shape)
assert "for t4 in [0, 7]:" in text
```

### Select loops

| Selection | Loops |
|---|---|
| `Loops::all()` | The loops of every level |
| `Loops::at(level)` | The loops of one level of the schedule |
| `Loops::marked(name, offset)` | The level `offset` places after a mark of the schedule, inside the mark |
| `.within(region)` | Of these, only the loops that lie wholly in the region |

Levels count from 0 in the order of `map`, after all edits. A tile of two loops adds two
levels in front of them, so its point loops are the levels 2 and 3. A level that only orders
statements counts too. `Scan::level` and the pseudocode of `lower` with an empty shape show
which loop has which level.

A level with one value counts as a loop with one iteration. A request that selects
no loop is an error, unless its region is empty for these parameters. `within` does not cut:
cut the region first, so that it has loops of its own.

### Cut around a region

`cut(region)` gives a region its own loops, before and after the others. A region is

- a set of values of the first levels, `{ [t0] : t0 < 4 }`, such as the result of `whole`, or
- a set of instances, `{ S[i] : i < 64 }`. The cut is at the first level that separates
  them from the others.

`whole(depth)` returns the tiles, as values of the first `depth` levels, from which
the bounds of the domain remove no point. With several statements this holds for each
statement that has an instance in the tile. To keep only the tiles that all of them reach,
intersect with the tiles of each statement. Skewed tiles work too, and so does a wavefront,
whose first level is a sum of tile indices. A level without a constant
extent for a fixed tile does not count. A stride that all instances share, such as
`(i + j) % 2 = 0`, is not a bound. If a map gives a statement its levels in pieces, each
piece counts with the equalities and strides of its own instances. If such a stride relates two coordinates of a skewed tile,
the computation can take seconds.

A cut is at the bounds of the region. A remainder, as in `{ [t0] : t0 % 2 = 0 }`, does not cut
a loop. A loop that the region does not reach stays whole. Generation can take
seconds for a region with dozens of pieces, or with instances that a skewed level mixes.
`Set::piece_count` shows the number. Copies at many levels of a skewed nest can take longer,
because each copy has its own proofs.

### Choose a form

There are three kinds of forms. The last request of each kind wins, and requests of
different kinds add up.

| Kind | Form | Result |
|---|---|---|
| Separation | `Whole` | One loop, with tests where statements need them. If no single pair of bounds describes its values, as for `i < N` or `i < M`, the loop runs over a union of ranges. `Separate` avoids that between statements. |
| | `Separate` | A new loop wherever a statement starts or stops, also at a parameter |
| Copies | `Unroll { by, aligned }` | A loop over blocks of `by` iterations with one copy for each, and loops for the rest. With several upper bounds the rest runs over a union: cut where one bound is the least to avoid that. |
| | `Flat` | One copy for each iteration and no loop. The loop needs a constant bound. |
| Mark | `Mark(name)` | A `LoopNode::Mark` around each loop |

Without a request, `lower` cuts the outermost loop that varies at constants where the
set of active statements changes. Every other level has one loop. If the caller can
stop a loop at run time, use `form(Loops::all(), Form::Whole)`.

Blocks start at the first iteration. Aligned blocks start at multiples of `by`, so
that a remainder by `by` is constant in each copy. A loop with several lower bounds has
aligned blocks too. A mark or a need of an unrolled loop applies to its loop over blocks.
A loop that is always shorter than a block stays as it is.

A loop becomes a binding and a test if its bounds, together with one fact of the context, show
that it runs at most once. The last, partial tile is an example.

To unroll and jam, tile the loops and request `Flat` for the point loops within the whole
tiles. This gives blocks of 4 by 2 iterations:

```rust
use icosa::schedule::{Form, LoopNode, Loops, Shape};
use icosa::{Edit, Problem, Set, Solver};

fn main() -> icosa::Result<()> {
    let problem: Problem = "domain = [N] -> { S[i, j] : 0 <= i, j < N }".parse()?;
    let schedule = problem.solve(&Solver::default())?;
    let tiled = schedule.edit(&[Edit::Tile { path: vec![], sizes: vec![4, 2] }])?;
    let full = tiled.whole(2)?;
    let shape = Shape::default()
        .cut(full.clone())
        .form(Loops::at(2).within(full.clone()), Form::Flat)
        .form(Loops::at(3).within(full), Form::Flat);
    let nodes = tiled.lower(&Set::universe(), &shape)?;
    let text = "\
for t1 in [0, floor(($N - 2) / 2)]:
    x0 = 4 * t0
    x1 = 2 * t1
    emit S[x0, x1]
    x1 = 2 * t1 + 1
    emit S[x0, x1]
    x0 = 4 * t0 + 1";
    let blocks = &nodes[0].body()[0];
    assert!(blocks.to_string().starts_with(text));
    let calls = LoopNode::walk(blocks.body()).filter(|node| matches!(node, LoopNode::Call { .. }));
    assert_eq!(calls.count(), 8);
    Ok(())
}
```

If the point loop has another loop inside, move it inward with `Edit::Interchange` first.

Generation stops with a `Limit` error after 16384 calls and cells beyond one per statement. Copies
of several nested loops multiply, and so do separate loops of many statements. A mark is
refused if its condition has more than 32 alternatives for one statement. Sums of floors that do
not nest can cause that.

### Require a property

`need` proves a property of the finished loops. If it does not hold, `lower` fails and
names parameters and indices where it fails.

| Need | Meaning |
|---|---|
| `Fixed` | Every run has the same number of iterations. `Scan::count` holds it. A loop over a union of ranges fails. |
| `Plain` | Nothing inside depends on a test: no `If`, no guard, no union of ranges and no loop that is either empty or runs once. |

## Give calls a value

`index(name, relation)` gives each call the value of a relation at its instance, for
example the slot of a ring buffer. The relation needs exactly one value for each
instance.

```rust
use icosa::schedule::{Form, Loops, Shape};
use icosa::{Problem, Set, Solver};

fn main() -> icosa::Result<()> {
    let problem: Problem = "domain = [N] -> { S[t] : 0 <= t < N }".parse()?;
    let shape = Shape::default()
        .form(Loops::at(0), Form::Unroll { by: 3, aligned: true })
        .index("slot", "{ S[t] -> [t mod 3] }".parse()?);
    let nodes = problem.solve(&Solver::default())?.lower(&Set::universe(), &shape)?;
    let text: String = nodes.iter().map(ToString::to_string).collect();
    assert!(text.contains("x0 = 3 * t4 + 1\n    emit S[x0] slot=[1]"));
    Ok(())
}
```

A value uses the loops around the call: inside a tile of 32, `i mod 32` is `x0 - 32 * t0`.
Several values can share one relation, `{ S[i] -> [i mod 32, floor(i / 32)] }`, or have a name
each. With more than about eight quotients, separate names are much faster: one relation solves
them together.

A relation from the name of a mark gives values to the mark. Its coordinates are the
levels around the mark: `{ kernel[t0] -> [32] }`.

## Split a program into kernels

`outline(nodes, name)` moves the body of each mark into a `Kernel` and puts a
`Launch` in its place. Equal bodies share a kernel. A kernel is a program of its own:
its first nodes read the outer indices from new parameters. The host checks the facts about
parameters, and the kernel relies on them, so run a kernel only where its host launches it. Each call of `outline` numbers
its kernels from 0, so split a program with one call.

```rust
use icosa::schedule::{Form, Loops, Shape, outline, rust};
use icosa::{Edit, Problem, Set, Solver};

fn main() -> icosa::Result<()> {
    let problem: Problem = "domain = [N] -> { S[i] : 0 <= i < N }".parse()?;
    let schedule = problem.solve(&Solver::default())?;
    let tiled = schedule.edit(&[Edit::Tile { path: vec![], sizes: vec![32] }])?;
    let shape = Shape::default().form(Loops::at(1), Form::Mark("tile".into()));
    let (host, kernels) = outline(tiled.lower(&Set::universe(), &shape)?, "tile");
    assert_eq!(kernels.len(), 1);
    assert!(rust(&host)?.contains("launch(0, &[t0"));
    assert!(rust(&kernels[0].body)?.contains("fn run"));
    Ok(())
}
```

`Edit::Mark` puts a mark into the schedule instead. A mark with a `level` moves with that
level when another edit inserts or swaps levels. A mark without one stays in front of its
group. It holds all loops of the group, so a cut inside it still gives one kernel.

A mark runs only if its body has an instance.

## Generated Rust

`rust(&nodes)` prints a function `run`. It takes `&BTreeMap<String, i128>` and a callback
`FnMut(&str, &[i128])` for the name and the coordinates of each call.

- With index values, the callback gets them as a second array.
- With launches, a second callback `FnMut(usize, &[i128])` gets the number of the kernel
  and its arguments, and also its index values if there are any.

`run` reads every parameter and
[selects plain i64 or checked i128 arithmetic](design.md#scan-arithmetic).
A missing parameter, an overflow or a parameter outside the context is an error before
the first callback. The [execution tests](../tests/loops.rs) compare complete traces from
compiled code with checked plans.

## C and CUDA

The [C backend](../backends/c) consumes the same nodes.
`icosa_c::emit(&nodes, &Options::default())?` gives a C11 function in 64-bit
arithmetic, with optional OpenMP. Rust supports wider integer ranges.

The [CUDA backend](../backends/cuda) also needs the operation and buffer
layout. It checks which lanes can run together and emits CUDA C++ for
independent maps and triangular recurrences. A callback alone gives no
information about memory hazards between lanes.

## Consume the loops

`lower` returns a list of `LoopNode` values to run in order. `LoopNode::walk` visits
them all.

| Node | Meaning |
|---|---|
| `Let` | Bind `index` to one floor, then run `body` |
| `If` | Run `body` once if all conditions of one list in `any` hold |
| `Scan` | Run `body` for each value in the union of `ranges`, in increasing order and once per value |
| `Assume` | The facts of the context, around the whole program |
| `Mark` | Run `body`. The name is for the caller. |
| `Call` | Call the statement with coordinates `0..arity` |
| `Launch` | Run a kernel with these arguments |

A `LoopRange` applies only if all conditions of its `guard` hold. It runs from
the largest `lower` to the smallest `upper` and keeps the values equal to
`phase` modulo `step`. Round each lower bound up and every other floor down,
including for negative values.

`Indices` holds the values of a call, mark or launch as a list of cases. The first case
whose tests all hold gives the values, and the last one has no test.

`Scan::level` is the level of the schedule that a loop runs over.
`schedule.mark_parallel(&mut nodes)?` sets `parallel` on each scan whose level
carries no required pair. In Python, ask `schedule.is_parallel(node.level)`. A node prints as
pseudocode.

`LoopIndex::terms(&form)` reads the variables of a form. A `Coordinate` belongs
to the statement, an `Outer` index is a level of the schedule or the number of a block,
and a `Floor` is an intermediate value. Each is bound by an enclosing `Let` or `Scan`. A
`Parameter` comes from the caller.
