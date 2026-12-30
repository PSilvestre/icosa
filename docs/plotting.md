# Plotting Icosa objects

Six rows share three input slots. Select `A[4]` to find its input, then select
`B[1]` to see both readers. Change the number of rows with the slider.

```python
import icosa as ic

rows = ic.Set("[N] -> { A[i] : 0 <= i < N }")
reads = ic.Relation("{ A[i] -> B[i % 3] }")
view = ic.plot(rows, reads, sweep={"N": range(6, 11)})
view.save("rows.html")
view.interactive()
```

Open the file offline or display the last line in a trusted Jupyter notebook.
Hover or tab to preview a point. Click or press Enter to pin it. Escape clears
the selection. Equal tuples link across panels. Solid outlines mark the point,
dashed outlines its direct neighbors.

## Follow a value through two writes

`First[]` writes a value, `Read[]` copies it and `Last[]` overwrites
the same slot. Select `Read[]` to see who supplies its value and which
write must wait.

```python
import icosa as ic

order = ic.Relation("{ First[] -> [0]; Read[] -> [1]; Last[] -> [2] }")
access = ic.Accesses(
    must_writes=ic.Relation("{ First[] -> X[0]; Last[] -> X[0] }"),
    reads=ic.Relation("{ Read[] -> X[0] }"),
)
facts = access.analyze(order.domain(), ic.Times(order))
facts.plot().interactive()
```

| Mark | Meaning in this example |
|---|---|
| Solid blue · flow (RAW) | `Read[]` gets the value stored by `First[]`. |
| Dashed orange · anti (WAR) | `Last[]` waits for `Read[]` to finish. |
| Dotted purple · output (WAW) | `Last[]` leaves the final value in the slot. |

If two accesses conflict without a guaranteed order, a red line joins
them in a separate panel. Arrows below it show possible dependences.
Opposite arrows can represent alternatives. Each kind has its own row,
even when two instances have several dependences. The row limit covers
all kinds and counts each unordered conflict once.

Use `ic.plot(facts, order)` to link events to their times.
The analysis already scopes the events.
A plain relation keeps only the pairs, so a union loses the kind labels.

## Trace a computation

A photo is decoded once and then resized. Only two thumbnails are requested.
Open circles mark the work that demand analysis can remove. Amber circles
mark conservative answers. The schedule below still runs the entire job.

```python
import icosa as ic

work = ic.Set("{ Decode[i] : 0 <= i < 4; Resize[i] : 0 <= i < 4 }")
reads = ic.Relation("{ Resize[i] -> Decode[i] : 0 <= i < 4 }")
wanted = ic.Set("{ Resize[1]; Resize[2] }")
needed = ic.Demand(work, reads).solve(wanted)
problem = ic.Problem.parse("""domain={ Decode[i]:0<=i<4; Resize[i]:0<=i<4 }
read={ Decode[i]->Resize[i] }
next={ Resize[i]->Decode[i+1] }""")
schedule = problem.solve()
buffers = {"Decode": (128 << 20, ["read"])}
ic.plot(needed, reads, schedule, domain=work, memory=buffers).interactive()
```

The arrows in `reads` point to inputs. The scheduling rule `read` points
from producer to consumer. Each sequential event advances the execution
group by one. Unordered siblings share a group. The storage diagram uses
inclusive lifetimes, from allocation through the final read. A red dot
marks the first group at peak live bytes. Reserved bytes count the
capacity of every slot.

For a slider that changes peak memory, blend all decoded inputs at once.
Each input must stay live until the blend reads it. Select a producer and
move the slider to follow its storage slot as the job grows.

```python
import icosa as ic

blend = ic.Problem.parse("""domain=[N]->{ Photo[i]:0<=i<N; Blend[] }
read={ Photo[i]->Blend[] }""")
buffers = {"Photo": (128 << 20, ["read"])}
demo = ic.plot(blend, blend.solve(), memory=buffers, sweep={"N": range(3, 10)})
demo.save("blend.html")
demo.interactive()
```

## Choose a view

| Python | Rust in `icosa_plot` | Shows |
|---|---|---|
| `rows.plot({"N": 6})` | `domain` | Unit cells, holes and integer points |
| `points.plot(arrows={"flow": facts.raw})` | `arrows` | Relations between the points of one space |
| `reads.plot(domain=work)` | `relation` | Source, image, arrows and degrees |
| `facts.plot()` | `dependences` | Flow, anti, output and unordered conflicts |
| `needed.plot(domain=work)` | `demand` | Required, retained and eliminated points |
| `problem.wavefronts().plot()` | `plan` on `Problem::wavefronts` | Earliest parallel groups under required orders |
| `schedule.plot()` | `plan` on a checked plan | Execution groups |
| `schedule.plot(memory=buffers)` | `plan` and `memory` | Execution and slot reuse |
| `problem.plot()` | `problem` | Scoped rule pairs |
| `problem.plot(conflicts=True)` | `problem` | A cycle or checked serial order at this binding |
| `proof.plot()` on a conflict | `conflict` | A cycle or witnesses against a clock family |

Arrow plots need one space with one or two coordinates. They keep points
without an arrow, bend long arrows around shorter ones and say when a pair
leaves the points. A set or arrow plot of one grid is cropped to it.

Blue source points map to teal image points. To inspect a skew, map
`A[i,j]` to `B[i,i+j]`. For a projection, map it to `B[i]`. Wide lattices,
nested tuples and dimensions beyond two use tuple lists. A single set in
`ic.plot` scopes relation sources and supplies the demand comparison.
Use `domain=` to disambiguate multiple sets.

## Plot samples

```python
import icosa as ic

grid = ic.Set("[N] -> { A[i,j] : 0 <= j <= i < N }")
counts = ic.curve(((n, grid.count(N=n)) for n in range(1, 13)), label="Cells")
costs = ic.tradeoffs([(2, 8), (3, 5), (4, 6), (6, 3)], x_label="Steps", y_label="Slots")
ic.plot(counts, costs).save("costs.pdf")
```

Curves connect integer samples in parameter order. Filled trade-off points
minimize both costs on the Pareto frontier. Open points are dominated.
A connecting line is a visual guide. Only samples represent observations.

## Rust

Add `icosa` and `icosa-plot` as path dependencies on the repository root
and its `plot/` directory, respectively. The core has no renderer dependency.

```rust,no_run
use icosa::{Set, Relation, Values};
use icosa_plot::{Figure, domain, relation};

let rows: Set = "{ A[i] : 0 <= i < 6 }".parse()?;
let reads: Relation = "{ A[i] -> B[i % 3] }".parse()?;
let params = Values::new();
let view = Figure::stack(vec![
    domain(&rows, &params, 128)?,
    relation(&reads, Some(&rows), &params, 128)?,
])?;
view.save("rows.html")?;
# Ok::<(), icosa_plot::Error>(())
```

## Limits and export

- Supply fixed parameter values or one sweep of up to 64 distinct integers.
  Drawing data across all frames is capped at 8 MiB.
  Use schedules before instantiation in sweeps. HTML contains every precomputed frame. SVG, PNG and PDF show the first.
- Each view enumerates finite inputs. Python defaults to 128 points, pairs
  or events per view. Set `limit` from 1 to 512. Excess work raises an error.
  Draw inside `ic.Request(limit=...).run` for a solver work budget.
- Use `.svg()` for a static diagram or `.html()` for a linked view.
  Both work in the browser wheel. `.save(path)` chooses the format by extension.
- Native builds also support `.png()` and `.pdf()`. Both need a system
  sans-serif font such as DejaVu Sans. PNG output is capped at 16 megapixels.
