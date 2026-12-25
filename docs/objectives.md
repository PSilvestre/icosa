# Choosing a schedule

Compare complete, legal schedules for the same problem. Give the
[example pipeline](../tests/data/objectives/pipeline.json) a 14-byte HBM
cap and the baseline wins in 13 ticks. At 15 bytes both fit, so the
10-tick schedule wins. Put peak bytes first to prefer the baseline again.

```sh
just replay tests/data/objectives/pipeline.json
```

Rust exposes four methods on `schedule::objectives::Objectives`.
Python, the CLI and Rust's `rank_json` accept the same file.

| Call | Inputs | Result |
|---|---|---|
| `rank` | Named `candidates`, explicit tiers | Distinct assessments and rejections |
| `best` | Serial `family`, nullable `memory_time` priority and weight | One checked schedule and its [serial measurements](memory.md) |
| `frontier` | Symbolic `family` with pools | [Nondominated choices](retention.md) for repricing |
| `improve` | Symbolic or timed `seed`, `search`, explicit tiers | Best assessment and completed trials |

Use empty tiers for `best` and `frontier`. They price the family's goals.
A memory-time price requires pools and a positive weight.

```python
import json
from pathlib import Path
import icosa

path = Path("tests/data/objectives/pipeline.json")
report = json.loads(icosa.rank(path.read_text()))
assert report["winner"] == "overlap"
```

## Improve one schedule

Start with [two separate loops](../tests/data/objectives/fusion.json).
One writes eight 16-byte buffers and the other reads them. Moving the
iteration coordinate ahead of the statement phase fuses the loops.
Each read now follows its write, so peak storage falls from 128 to 16 bytes.

```sh
just replay tests/data/objectives/fusion.json
```

Use `Objectives::improve(&problem, &seed, &search)`. The file puts
`seed` and `search` inside `call.improve`. The seed names one map or solver.

- The baseline must give one affine or floor expression per statement
  and coordinate. A family is not a single seed. Omit `tile_sizes` to skip
  tiling. Other edits fuse or distribute loops, prioritize a statement
  and its predecessors, interchange axes or shift one statement by one tick.
- Icosa checks each proposed map against the original domain, hard rules
  and storage orders. It accepts a strict decrease in total excess bytes,
  breaking ties by the ordered cost tiers. An improvement restarts search
  from that map.
- If no single edit improves the result, try one more edit from each tied
  map in proposal order. A tie never replaces the best map. Set
  `"lookahead": false` for single edits only. Both levels share the budgets.
- `attempts` counts proposals, including rejected edits. The optional
  `work_budget` covers search after measuring the seed. Either can be zero.
  Stopping returns the last completed best result. The enclosing request
  limit, deadline, workspace limit and scoring errors still abort the call.

The improvement report contains the initial costs and one full
`best` assessment. Check `winner` before using the map. A null winner
means every measured schedule exceeded a cap. A completed neighborhood
only rules out improvements among the edits tried.

Reuse `best.candidate` directly as the next baseline, even under a
different cost model. Rust accepts `Candidate::from(result)`. Each run
checks the map again and measures it under the new inputs.

```python
request = json.loads(Path("tests/data/objectives/nest.json").read_text())
request["call"]["improve"]["search"]["attempts"] = 1
report = json.loads(icosa.rank(json.dumps(request)))
request["call"]["improve"]["seed"] = report["best"]["candidate"]
report = json.loads(icosa.rank(json.dumps(request)))
assert report["best"]["scores"] == ["1"]
```

`focus` records the evidence that guided each round. The largest capacity
overrun takes priority. Otherwise Icosa uses a first-tier measurement
or the critical path. When several bindings reach the same timed peak,
the violation report uses the first. Search uses the last with an
allocation. A peak lists physical allocations and outstanding holds.
A wait names the actual producer and consumer. Starting at
`best_trial`, follow `parent` links in `trials` back to the seed at zero.
Trial IDs start at one. A `tied` parent explains a two-edit improvement.
Axis numbers refer to the parent map.

Use `Schedule::from_map` to check and edit a selected map.
It preserves the serial order. Optional sibling orders cannot be recovered
from a serial map. Recheck costs after further edits.

## Candidates and limits

Use the [pipeline file](../tests/data/objectives/pipeline.json) as a template.
Set `icosa` to the producing version. Supply the parsed `problem` (domain
and named rules), parameter `context`, enumeration `limit`, `machine`,
`layout`, statement `costs`, `tiers` and one `call`. Both `request_limit`
and `workspace_limit` are required. Use null for no bound. A limit aborts
the comparison. Store byte capacities and point coordinates as decimal strings.

- Start `call.rank.candidates` with one baseline. A candidate has a distinct
  `name` and a `source` containing one of `schedule_map`, `solve` or `family`.
  A supplied map must be injective and cover the entire domain. A solve uses
  the full solver settings from a [saved solve](replay.md), including tie order.
- A family takes the shared solver settings and enumerates legal normalized
  clocks in declaration order. It cannot be the baseline. Members get names
  such as `tiny#1`.
- Check every original hard rule globally. With `layout.pools`,
  order every acquire before its distinct holds. Invalid inputs abort.
  Only hard rules create timing edges. A concurrent read before its
  acquire completes is an error. Include completion waits in the graph.
  Identical stored maps reuse the first entry. The first minimum wins.
  Search guidance affects generation only. No global optimum is implied.

## Measurements

Choose `"none"`, supplied `pools` or serial `slots` for the layout.
With `"serial"`, each statement costs one by default. Supply nonnegative
integer overrides in `costs`. Other machines require an empty cost map.
Serial storage uses inclusive positions in the priority order.

With `machine.timed`, give a bounded context binding every parameter. A
`task` has integer `duration` and simultaneous `demands` on named
renewable capacities. A point override replaces its task, for example
`{"statement":"A","coordinates":["2"],"task":{"duration":4,"demands":{"gpu":1}}}`
in `machine.timed.overrides`.

Timestamps prioritize ready events. Start the earliest one that fits.
Run it to completion. Independent tasks may overlap. Supply all queue
orders, barriers, waits and releases as dependencies. Include alias
backing and scratch in [storage](retention.md). Acquire at start and
retain through completion of every hold. Count allocations once and
allocate before releasing at tied ticks. The result models these inputs
and makes no prediction about undeclared hardware effects.

| Metric | Unit and meaning |
|---|---|
| `"makespan"` | Last completion tick |
| `{"idle":"gpu"}` | Unused capacity × ticks, including fill and drain |
| `{"wait":"send"}` | Largest delay from predecessor completion to successor start on a required rule |
| `"memory_time"` | Physical bytes × elapsed ticks or serial cost units across all pools |
| `{"work":"send"}` | Maximum serial cost strictly between endpoints |
| `{"peak":"hbm"}` | Peak physical bytes in this pool |
| `{"distance":"send"}` | Maximum absolute difference in launch positions. Adjacent launches are one apart. |
| `{"gap":"send"}` | Maximum absolute first timestamp coordinate difference |
| `{"miss":"send"}` | One if any first coordinates differ, zero otherwise |

Use `distance` for locality in a timed execution. The simulator numbers
events as it launches them, including launches at the same tick.
A blocked event can launch later than its position in the schedule map
suggests. Tiling can reduce `gap` while leaving every launch unchanged.
The [loop nest](../tests/data/objectives/nest.json) reduces the worst
launch distance from 25 to 1 by fusing two dimensions.

With `"symbolic"`, Icosa computes symbolic peak, gap and miss maxima.
A peak then uses serial timestamp cuts. Slot reservations are separate.
Empty rules cost zero. An unavailable or unbounded measurement fails.

## Costs and evidence

Minimize tiers lexicographically after enforcing every pool cap at every
binding. Supply integer weights and unit conversions explicitly. For
example, square the number of ticks beyond 10 with this tier.

```json
{"worst":{"product":[
  {"positive":{"sum":["makespan",{"constant":-10}]}},
  {"positive":{"sum":["makespan",{"constant":-10}]}}
]}}
```

`worst` maximizes the entire expression at one binding. `independent`
first maximizes each leaf separately and then evaluates the expression.
Both support nested sums, products, maxima (`maximum`) and positive parts
with exact integers. Symbolic `worst` accepts a single measurement or
constant. A combined symbolic maximum requires a separate proof and
returns `Unsupported`. Rust's `Cost` tree can also be inspected or
evaluated against a map of measurements outside the search.

The ranking report lists scores and top-level additive terms as
decimal strings. `first_difference` indexes the first deciding tier
against a fitting baseline. `witnesses` index observations. Execution
indices refer to the displayed order. Violations give a binding, cut,
bytes and cap. A null winner means no evaluated candidate fit. Inspect
`rejected` for duplicates, stalls and exhausted families before drawing
conclusions. Ranking indices start at zero.
