# Icosa for Python

Install from the repository root with Rust and Python 3.10 or later.

```sh
uv venv
uv pip install ./python
```

Run the examples from the repository root with that environment’s Python.
Each code block starts with its own imports.
Use `just python-test` to build and test a wheel in an isolated environment.

For a structured introduction, read the [course](https://pedrosilvestre.com/projects/icosa/guide/).
Its 13 chapters explain polyhedral compilation with Icosa. The exercises have
solutions. Run `just course` from the repository root to edit the notebooks.

## Start with a grid

Change the extents and inspect the resulting points in the [notebook](tour.ipynb).
Use the same code in a Python shell.

```python
import icosa as ic

N, M = ic.params("N M")
i, j = ic.indices("i j")
A, B = ic.spaces("A B")
grid = A[i, j].where(i.in_range(N), j.in_range(M))
reads = A[i, j].to(B[i - 1, j], i > 0)

assert grid.count(N=4, M=6) == 24
assert A[3, 5] in grid.bind(N=4, M=6)
assert reads[grid.bind(N=4, M=6)].count() == 18
```

`in_range(stop)` starts at zero. `in_range(start, stop)` includes
`start` and excludes `stop`. You can also pass names separately, as in
`spaces("A", "B")`. Use `Space("A B")` for a single name containing a space.

`repr(grid)` shows the constraints with local coordinate names. `str(grid)`
gives the interchange syntax. In a notebook, small fixed sets and relations
also show their points or edges. Larger or unbounded inputs fall back to
text. Diagram queries and loop lowering have a separate work limit.

For [linked diagrams and file export](../docs/plotting.md), try a slider.

```python
import icosa as ic

rows = ic.Set("[N] -> { A[i] : 0 <= i < N }")
reads = ic.Relation("{ A[i] -> B[i % 3] }")
ic.plot(rows, reads, sweep={"N": range(1, 9)}).interactive()
```

## Query a set

Eight iterations read from a three-element buffer. Which elements do the
first two iterations need?

```python
from icosa import Relation, Set

reads = Relation("{ C[i] -> P[i % 3] : 0 <= i < 8 }")
first_two = Set("{ C[0]; C[1] }")
assert reads.image(first_two) == Set("{ P[0]; P[1] }")
assert reads.range().count() == 3
```

`image` follows the arrows from a set. `range` includes the targets
of all eight iterations. Each distinct target counts once.

| Task | Start here |
|---|---|
| Work with points | [Typed expressions](#build-sets-and-relations) · [Comparisons](#compare-many-sets-or-relations) · [Counts and bounds](#reuse-a-parameterized-result) |
| Order iterations | [Schedules](#schedule-a-domain) · [Named rules](#build-named-rules) · [Solver choice](#choose-a-solver) |
| Use the result | [Execution](#inspect-a-finite-execution) · [Memory](#finite-memory-plans) · [Generate Rust](#lowering) |
| Investigate a failure | [Diagnosis](#diagnose-an-unsuccessful-solve) · [Saved solves](#save-a-solve) · [Request limits](#request-controls) |
| Reuse compiler analyses | [Demand](#restrict-computation-to-demanded-points) · [Storage and donation](#check-storage-under-an-external-schedule) |
| Reduce call overhead | [Batched queries](#batch-queries) |

The installed package includes [type signatures](icosa.pyi) for editor completion.

Values never change. A copy is the value itself. `Set`, `Relation`,
`RationalSet`, `Space`, `Rule`, `Problem`, `Schedule` and `Case` can be
pickled. `Error` is the base class of every exception that means "no result",
such as `Limit`, `Stalled` and `Violation`. Invalid input raises `ValueError`.

## Schedule a domain

```python
from icosa import Problem, Relation, Set

domain = Set("{ A[i] : 0 <= i < 4 }")
dependencies = Relation("{ A[i] -> A[i-1] }")
problem = Problem(domain, dependencies)
schedule = problem.solve()
problem.check(schedule)
assert schedule.instantiate().steps == [[("A", [i])] for i in (3, 2, 1, 0)]
assert schedule.guarantees(dependencies.restrict(domain, domain))
assert schedule.loops()
```

Each arrow goes from earlier to later. Icosa clips both endpoints to the
domain, so the edge from `A[0]` to `A[-1]` drops out. Unknown statements
raise `ValueError`.

`solve` uses Pluto by default and returns a checked `Schedule`. A `Stalled`
exception means the solver could not extend its chosen rows. A different
[solver](#choose-a-solver) may still succeed. The schedule keeps its problem,
so you can reuse it after other solves.

| Result | Meaning |
|---|---|
| `map()` | One serial execution as a map from instances to unique times |
| `order()` | All ordered pairs. Instances that may run in any order do not occur |
| `bands()` | Each `Band` with its path, levels and proved flags |
| `is_parallel(level)` | Whether the level carries no required pair |
| `carried_dependence(level)` | One pair that keeps the level serial, or `None` |
| `problem` | The problem with its `domain` and `rules` |
| `loops()`, `rust()` | [Pseudocode and source](#lowering) |
| `times` | The order alone, for [storage proofs](#check-storage-under-an-external-schedule) |
| `to_json()` | A file for `Schedule.from_json`, which checks every rule again |

`guarantees(pairs)` checks strict order for every parameter value and
rejects pairs outside the domain.

`problem.check` accepts a schedule or a map to times. Use `check_order`
for a strict partial order including transitive pairs. Both check the
original scoped rules. Check coverage separately from missing order.

```python
from icosa import Problem, Relation, Set

domain = Set("{ A[i] : 0 <= i < 4 }")
dependencies = Relation("{ A[i] -> A[i-1] }")
problem = Problem(domain, dependencies)
order = problem.solve().order()
problem.check_order(order)
scoped = dependencies.restrict(source=domain, target=domain)
outside = dependencies.restrict(source=domain) - scoped
assert outside.sample() == (("A", [0]), ("A", [-1]), {})

incomplete = order - Relation("{ A[2] -> A[1] }")
missing = scoped - incomplete
assert missing.sample() == (("A", [2]), ("A", [1]), {})
```

`restrict` accepts a source set, a target set or both. A set sample
contains a point and bindings. A relation sample contains both endpoints
and bindings. Unused parameters may be absent. Empty inputs return
`None`. Sampling needs no finite bound.
A `Violation` gives the required `rule`, `before`, `after` and `parameters`.
Its `reason` is `"missing_clock"`, `"reversed"` or `"unordered"`.

### Edit a schedule

An edit changes the levels below one path. A path lists child numbers from
the root and defaults to the root. `schedule.path(name)` gives the path of
a statement.

```python
from icosa import Edit, Problem, Set

problem = Problem.parse("domain={A[i]:0<=i<8;B[i]:0<=i<8}\nread={A[i]->B[i]}")
halves = [Set("{ A[i] : 0<=i<8 }"), Set("{ B[i] : 0<=i<8 }")]
split = problem.solve().edit([Edit.split(halves)])
tiled = split.edit([Edit.tile([4], path=split.path("B"))])
assert tiled.map() != split.map()
```

`split` runs its filters in order, or in any order with `unordered=True`.
`tile`, `interchange` and `strip` change the levels. `mark` names them.
`edit` checks the final schedule once against the original rules.
`Schedule.from_map(problem, map)` checks a map from elsewhere, and
you can edit the result.

`Bound(schedule, effects)` keeps the access facts of the instances through
every edit. Only a `Bound` schedule can repeat reads with `expand` or insert
instances with `extend`. `bound.schedule` gives the schedule back.

## Change objectives between solves

Use [`icosa.rank`](../docs/objectives.md) to compare complete schedules
by modeled execution time, memory caps and custom costs. Use `Goals`
to guide the solver.

For [guided search](../docs/objectives.md#improve-one-schedule), start
with one schedule. Check that the selected map fits before lowering it.

```python
import json
from pathlib import Path
import icosa

source = Path("planning/tests/data/objectives/fusion.json").read_text()
report = json.loads(icosa.rank(source))
if report["winner"] is not None:
    spec = json.loads(source)["problem"]
    problem = icosa.Problem(icosa.Set(spec["domain"]), dependencies=icosa.Relation(spec["rules"][0]["pairs"]))
    candidate = report["best"]["candidate"]
    times = icosa.Relation(candidate["source"]["schedule_map"])
    schedule = icosa.Schedule.from_map(problem, times)
    assert schedule.rust()
```

To optimize further, set `candidates` to `[candidate]` in the decoded
input and pass it to `icosa.rank` again.

To guide a solver directly, give it goals.

```python
from icosa import Goals, Problem, Relation, Set, Solver

domain = Set("{ A[i]:0<=i<4; B[0] }")
problem = Problem(domain, Relation("{ A[i]->A[i+1] }"))
early = Relation("{ A[0]->B[0] }")
late = Relation("{ A[3]->B[0] }")
first = problem.solve(Solver.pluto(goals=Goals().near(early)))
last = problem.solve(Solver.pluto(goals=Goals().near(late)))
assert first.map() != last.map()

goals = Goals().near(early).align(late).tier({"align": 2, "near": 1}).tie_break(["B", "A"])
result = problem.solve(Solver.pluto(goals=goals))
```

`near` favors short gaps. `align` favors equal steps. Both are optional
and apply to the solves that use these goals, under the rule names `near`
and `align`. Duplicate names are errors, including names already declared
on the problem. `tie_break` orders statements that share a time. It can
never reverse a required edge.

For preferences that persist across solves and appear in observations,
pass a list of named rules to the constructor.

```python
from icosa import Problem, Relation, Rule, Set

domain = Set("{ A[i] : 0 <= i < 4; B[0] }")
problem = Problem(domain, [
    Rule.before("dependencies", Relation("{ A[i] -> A[i+1] }")),
    Rule.near("near", Relation("{ A[0] -> B[0] }")),
    Rule.align("align", Relation("{ A[3] -> B[0] }")),
])
assert set(problem.linearize().observations) == {"near", "align"}
```

Each `tier` adds a lower-priority group of weighted objectives. Explicit
tiers score only the listed objectives. Feautrier scores soft rules only
with explicit tiers.

## Build sets and relations

```python
from icosa import Problem, param, spaces, var

N = param("N")
i = var("i")
A, C = spaces("A", "C")

domain = (A[i] | C[i]).where(0 <= i, i < N)
edge = A[i].to(C[i])
result = Problem(domain, edge).solve()
assert result.map().domain() == domain
```

`A[i]` describes a tuple. Call `.where(...)` to form a set, or
`.where()` for an unrestricted tuple. A common predicate applies
independently to each tuple in a union. Each must bind all the coordinates
used by that predicate. Parameters stay free even inside a tuple.
Use `Space("A")` for one space and `A[()]` for a scalar.

`.to` binds names across two endpoints and returns a relation. Add
predicates after the target, as in `A[i].to(C[i + 1], i >= 0)`.
Separate comparisons with commas or combine them with `&`, `|` and `~`.
A chained comparison like `0 <= i < N` raises `TypeError`.

```python
from icosa import Set, Space, var

X = Space("X")
i, j = var("i"), var("j")
stencil = X[i, j].to(X[i + 1, j]) | X[i, j].to(X[i, j + 1])
origin = X[0, 0].where()
assert stencil.image(origin) == Set("{ X[1,0]; X[0,1] }")
assert stencil.preimage(origin) == Set("{ X[-1,0]; X[0,-1] }")
```

`image` follows arrows from a set. `preimage` follows them backwards.
Both return sets. `reads[domain]` is `reads.image(domain)` and `reads.T`
is `reads.reverse()`. Compose in traversal order with `reads.then(next_map)`.
Use `restrict` to keep the corresponding pairs.

Truth testing a set or relation checks whether it has **any** member
under **any** binding. Use `bind` to select a binding first. A membership
test like `A[2] in domain` requires a concrete tuple and a fixed domain.

## Simplify a set

`simplify` preserves all points. `gist` preserves them inside a context.

```python
from icosa import Set

domain = Set("{ A[i] : 0 <= i < 10 }")
context = Set("{ A[i] : i >= 0 }")
assert domain.simplify() == domain
assert (domain.gist(context) & context) == (domain & context)
```

## Evaluate a piecewise function

A `Piecewise` checks that each input has at most one output. Here each block
of four iterations gets a tile number. Add an offset and prepare the mapping
once to query it with different parameter values.

```python
from icosa import Piecewise, Relation

tile = Piecewise(Relation("{ A[i] -> Tile[floor(i/4)] : i >= 0 }"))
offset = Piecewise(Relation("[K] -> { A[i] -> Tile[K] }"))
lookup = (tile + offset).prepare()
assert lookup.evaluate(("A", [9]), K=3) == ("Tile", [5])
assert lookup.evaluate(("A", [-1]), K=3) is None
```

Use `+`, `-`, `min` and `max` on matching input and output spaces. The
extrema compare whole tuples lexicographically. Multiply by an integer
with `*`, filter inputs with `restrict`, and compose in execution order with
`then`. The [exact relation](../docs/algebra.md#piecewise-functions) is
available as `graph` before preparation.

## Compare many sets or relations

```python
from icosa import Set

a = Set("{ A[i] : 0 <= i < 10 }").prepare_comparison(budget=256)
b = Set("{ A[i] : 5 <= i < 10 }").prepare_comparison(budget=256)
assert b <= a and a != b
answer = b.try_is_subset(a, budget=32)
```

Preparation spends up to the given work allowance on optional range checks.
`==` and `<=` remain exact. `try_is_equal` and `try_is_subset` return
`None` if their local allowance runs out. To enforce a hard limit, use
[`Request.run`](#bound-algebra-and-operators). Request errors propagate.

## Build named rules

```python
from icosa import Problem, Relation, Rule, Set

domain = Set("[N] -> { A[i] : 0 <= i < N; C[i] : 0 <= i < N }")
edge = Relation("{ A[i] -> C[i] }")
problem = Problem(domain, [Rule.before("data", edge), Rule.near("reuse", edge)])
times = problem.solve().map()
assert times.domain() == domain and times.is_injective()
```

Use `Builder` for explicit parameter lists or guard-only variables.
The `parameters` property includes unused declarations in name order.

```python
from icosa import Builder, Set, param, var

N = param("N")
i, k = var("i"), var("k")
evens = Builder().exists(["k"]).set(("A", [i]), [i == 2 * k, i < N])
assert evens == Set("[N]->{A[i]:i%2=0 and i<N}")
```

Combine many pieces in one call to `Set.union_all` or `Relation.union_all`. When only the domain changes, reuse the same `Rule` objects. Each `Problem` restricts both endpoints to its own domain. Call `points()` or `pairs()` only when you need the individual instances.

`Problem.parse` reads [native rules](../docs/scheduling.md#build-dependencies-without-text). `Set` and `Relation` accept ISL integer syntax.

## Inspect a finite execution

```python
from icosa import Problem, Relation, Rule, Set

domain = Set("[N] -> { A[i] : 0 <= i < N; C[i] : 0 <= i < N }")
edge = Relation("{ A[i] -> C[i] }")
problem = Problem(domain, [Rule.before("data", edge), Rule.near("reuse", edge)])
result = problem.solve("shared")
plan = result.instantiate({"N": 3})
assert plan.steps[0] == [("A", [0]), ("C", [0])]
assert plan.observations["reuse"].gap == 0
assert plan.guarantees(edge.restrict(domain, domain))
```

Each list in `steps` is one occupied outer step. Events inside it still
execute in order. `plan.guarantees` checks just this assignment.
Each nonempty preference declared on the problem has a maximum gap in
occupied steps and a witnessing `pair`. Preferences in `Goals` leave
these observations unchanged. The `limit` caps instances and total rule
pairs separately. Either bound raises `Limit`.

## Diagnose an unsuccessful solve

```python
from icosa import Problem, Solver

reverse = Problem.parse("domain={A[i]:0<=i<3}\nprev={A[i]->A[i-1]}")
assert reverse.diagnose_cycle() is None
conflict = reverse.diagnose_family()
assert conflict is not None
assert conflict.kind == "exhausted" and conflict.rules == ["prev"]
witness = conflict.witnesses[0]
assert witness.rule == "prev" and len(conflict.clocks) == 1
assert reverse.diagnose_family(Solver.shared(coefficients=[[-1]])) is None
```

`diagnose_cycle(params)` checks one finite input. A cycle lists the
required edges in traversal order. `diagnose_family(solver)` checks the
slopes and offsets of a shared solver across all parameter values. Each
witness gives a required pair and its parameter values. `conflict.clocks`
holds the clock that each witness rejects as `(coefficients, ordered_offsets)`.
It is empty for a cycle.
Both queries return an inclusion-minimal set of conflicting rules or
`None`. A limit raises `Limit` with the exhausted `resource`.
A stalled affine solve alone proves neither conflict.

### Find parameters that cause a cycle

```python
from icosa import Problem

problem = Problem.parse("domain=[N]->{A[]}\nback=[N]->{A[]->A[]:N=1}")
result = problem.analyze_cycle()
assert result.kind == "cycle" and result.parameters == {"N": 1}
assert result.witnesses[0].rule == "back"
smaller = result.problem()
assert smaller is not None and smaller.diagnose_cycle() is not None
assert problem.analyze_cycle({"N": 0}).kind == "acyclic"
```

Supply any subset of the parameters. A cycle gives one binding and its
required edges. `problem()` returns a problem with only those concrete
edges and no free parameters. It returns `None` for both other outcomes.
`"acyclic"` rules out cycles for every matching binding. Icosa can prove
this by checking a ranking against every required dependency.
`"inconclusive"` leaves the question open.

The `budget` (default 65,536) covers the whole analysis. Reaching it
returns `"inconclusive"`. An enclosing `Request` also charges this work
and raises `Limit` if its limit runs out first or at the same time.

### Explain one search

```python
from icosa import Problem, Request

problem = Problem.parse("domain={S[i]:0<=i<=5}\nprev={S[i]->S[i-1]}")
report = problem.explain()
assert report["outcome"] == "checked"
assert report["carried"][0]["rule"] == "prev"

request = Request(explain=True)
schedule = request.run(problem.solve)
assert request.explanation["solver"] == "pluto"
```

`explain` runs a fresh search and also reports stalled and limited
outcomes. To observe an existing call, run it in `Request(explain=True)` and
read `request.explanation` afterwards, including after catching `Stalled`
or `Limit`. It describes the last solve in the call and
stays `None` if no solver ran.

Each attempt records a strategy, the work spent and the peak workspace so
far. Its remaining links identify strict rules still under consideration.
The `carried` entries are pairs that make a level serial. `is_parallel(level)`
records them, so call it inside `run` to include them.

`problem.explain(solver, request=Request(limit=...))` solves once and returns
the evidence, also when the solve fails or a limit stops it.

## Choose a solver

Pass a name, or a `Solver` with options. `"pluto"` is the default.
`"feautrier"` carries whole dependence pieces first. `"auto"` tries
Feautrier when Pluto stalls or meets a limit of its own. `"shared"` gives all statements one
slope. The [solver names](../docs/scheduling.md#solver-names) match the CLI.

```python
from icosa import Goals, Problem, Solver

problem = Problem.parse("domain={A[i]:0<=i<4;C[i]:0<=i<4}\ndata={A[i]->C[i]}\nreuse={A[i]~C[i]}")
goals = Goals().tier({"reuse": 3})
result = problem.solve(Solver.pluto(goals=goals, max_coefficient=8, parametric=False))
other = problem.solve(Solver.shared(goals=goals, coefficients=[[1]], max_offset=4))
```

Omitted settings use the solver defaults. `budget` bounds one search and
defaults to 100,000. A zero budget is an explicit bound. A
[`Request`](#request-controls) separately bounds the work of the entire call.

`parametric=False` removes parameter terms from the rows and keeps the
domain symbolic. See the
[row objectives and model limits](../docs/design.md#pluto-style-bands).
`Solver.shared` selects candidate slopes and bounds the offset of each
statement. `Solver.shared(weights=[("reuse", 0, 3)])` changes its default
costs. The numbers are the priority and the weight. Lower priorities win.
Unlisted rules retain their defaults. Goals with tiers exclude weights.

## Save a solve

A `Case` holds a problem, a solver and the request limits. Its JSON text
repeats the same solve elsewhere, including one that fails.

```python
from icosa import Case, Goals, Problem, Solver

problem = Problem.parse("domain={ A[]; B[] }")
solver = Solver.pluto(goals=Goals().tie_break(["B", "A"]))
case = Case(problem, solver, limit=10_000)
saved = Case.from_json(case.to_json())
assert saved.solve().map() == case.solve().map()

request = saved.request(explain=True)
request.run(lambda: saved.problem.solve(saved.solver))
assert request.stats["total"] <= 10_000
```

`Case.solve` starts a request with the saved limits, so call it outside
`Request.run`. To inspect counters or the search, run the solve in
`case.request()`. Deadlines are not saved.
Use `saved.problem.diagnose_cycle({"N": 4})` to check a concrete binding
without repeating the search.
For repeated solves from the command line, see
[saved cases](../docs/replay.md).

## Keep fractional points

`RationalSet` reads unions of closed rational polyhedra. Each entry of `pieces` gives a tuple name and its halfspaces. A row lists parameter coefficients, then tuple coefficients, then the constant. The affine expression must be nonnegative.

```python
from icosa import RationalSet

half = RationalSet("{ rat: X[i] : 2i = 1 }")
assert half.pieces[0][0] == "X"
assert half.integer_points().is_empty()
```

## Reuse a parameterized result

Use `bind` to fix several parameters on a set or relation in one call.
Omitted parameters remain symbolic.

```python
from icosa import Set

tiles = Set("[N,W,P] -> { A[i] : 0 <= i < N and i < W + P }")
tile = tiles.bind({"N": 8, "W": 3})
assert tile.parameters == ["P"]
assert tile.count({"P": 1}) == 4
```

Use `count` at one binding. To evaluate the same count repeatedly,
prepare it with `cardinality`.

```python
from icosa import Set

triangle = Set("[N] -> { A[i,j] : 0 <= j <= i < N }")
size = triangle.cardinality(budget=64)
assert size({"N": 1_000_000}) == 500_000_500_000
assert size({"N": -1}) == 0
assert triangle.bounds(1)({"N": 3}) == (0, 2)
assert triangle.histogram(1, {"N": 3}) == [([0], 3), ([1], 2), ([2], 1)]
```

For a relation with one input space, give each input coordinate a fresh
parameter name. Distinct outputs count once even if two pieces overlap.

```python
from icosa import Relation

outputs = Relation("{A[i]->B[j]:0<=j<i}").fibers(["k"])
count = outputs.cardinality()
cost = outputs.weighted(Relation("{B[j]->[2*j+1]}"))
assert count({"k": 5}) == 5
assert cost({"k": 5}) == 25
assert cost({"k": -1}) == 0
```

### Count inputs shared by tiles

Each tile needs two samples and a scalar bias. Tile 0 and tile 1 both
read `X[1]` and `Bias[]`. Count distinct inputs with `range()` and
distinct tile–input pairs with `wrap()`.

```python
import icosa as ic

reads = ic.Relation("{ Tile[t] -> X[i] : 0<=t<2 and t<=i<=t+1; Tile[t] -> Bias[] : 0<=t<2 }")
assert reads.range().count() == 4
pairs = reads.wrap()
assert pairs.count() == 6
assert pairs.fix(0, 0).unwrap() == reads.restrict(source=ic.Set("{ Tile[0] }"))

users = reads.T.by_source()
tiles_per_sample = users["X", 1].fibers(["i"]).cardinality()
assert [tiles_per_sample(i=i) for i in range(3)] == [1, 2, 1]
assert users["Bias", 0].fibers([]).count() == 2
```

`by_source()` keys each relation by the source name and number of
coordinates. It rejects ambiguous keys for distinct nested spaces.
`wrap()` preserves both endpoint spaces. `unwrap()` expects a set of
anonymous pairs such as `{ [Tile[0] -> X[1]] }`. Use `unwrap().pairs()`
to inspect the named endpoints of a finite selection.

The difference between six pairs and four inputs measures repeated work
only if each tile computes each input once and shares nothing with other
tiles. See
[Footprints and communication](https://pedrosilvestre.com/projects/icosa/guide/footprints/).

### Other counts and bounds

`infinite_fibers()` finds inputs with infinitely many outputs.
`moment([0, 1])` sums coordinate products. `sum(0, params)` sums one
coordinate at a fixed binding. Counts and sums have no limit unless you pass
`budget`. `above(limit)` returns a parameter set for supported
linear and floor expressions.

Bounds are inclusive. An absent fiber returns `None`. An unbounded endpoint is `None` inside a pair. Pass `name="A"` when more than one tuple is present. `Limit` means a query was inconclusive. For reachability, check `closure.is_exact` before treating membership in `closure.relation` as proof of a path.

Use `s.integer_hull()` on a set or relation to fill integer holes inside its closed convex hull. Each tuple space has a separate hull. Parameters participate as coordinates, so restrict them first to convexify a single fiber. For example, `Set("{ A[0]; A[2] }").integer_hull()` includes `A[1]`.

These parts have no Python form:

| Rust | Reason |
|---|---|
| Matrices and polyhedra | Building blocks of the solvers |
| Objectives and retention as objects | [`rank`](../docs/objectives.md) takes and returns JSON |
| Reductions and conditional validity | They annotate Rust compiler passes |
| ISL adapter | It links ISL into a Rust or C program |

## Batch queries

Pass dictionaries for generated bindings. For a single call, keywords
can supplement a dictionary. Passing a name twice raises `TypeError`.
Sets and relations reject undeclared parameter keywords. An extra entry
in a dictionary is ignored, so several queries can share a mapping.
Use the dictionary form for a parameter named `limit`, `budget` or `params`.

```python
from icosa import Relation, Set

rows = Set("[N] -> { A[i] : 0 <= i < N }")
sizes = [{"N": n} for n in (1, 4, 8)]
assert rows.count_many(sizes) == [1, 4, 8]
count = rows.cardinality()
assert count.evaluate_many(sizes) == [1, 4, 8]
shift = Relation("{ A[i] -> A[i+1] }")
sources = [rows.bind(size) for size in sizes]
assert shift.image_many(sources) == [shift[source] for source in sources]
```

Each batch returns results in input order or raises on failure. The
`count_many` budget applies per count. Use `Request.run` to bound the whole
batch. For supported symbolic counts, prepare `cardinality()` once and
reuse it with `evaluate_many`. Batch operations release the GIL.
Run `python tools/bench/python_api.py` with the installed wheel to compare
calling-thread CPU time per query for one, 64 and 1,024 inputs.

## Restrict computation to demanded points

A read maps a consumer to its input. Reuse a `Scope` to clip reads to
declared domains or pass the domain directly to `Demand`.

```python
from icosa import Demand, Relation, Scope, Set

scope = Scope(Set("{ Y[i] : 0<=i<8; X[i] : 0<=i<8 }"))
reads = Relation("{ Y[i] -> X[i]; X[i] -> X[i-1] }")
needed = Demand(scope, reads).solve(Set("{ Y[3] }"))
assert needed.is_exact
assert needed.points == Set("{ Y[3]; X[i] : 0<=i<=3 }")
assert needed.status("X") == "exact"

physical = reads | Relation("{ Y[3] -> X[7] }")
safe = needed.validate(physical, candidates=needed.boxed())
assert safe == Set("{ Y[3]; X[i] : 0<=i<8 }")
```

If a cycle exhausts its local `budget`, its status becomes `"unknown"`.
Icosa keeps that entire domain. Affected inputs can have status `"cover"`.
Unreached spaces are `"empty"`. An enclosing `Request` limit raises an
exception. See [demand and validation](../docs/algebra.md#required-points-and-safe-domains).

## Check storage under an external schedule

First check the clock against the original problem. `Times` holds the
imported order for extra obligations. A checked schedule has the same
object as `schedule.times`. To keep groups of statements unordered after
the first level, pass `unordered=[(1, [["A"], ["B"]])]`.

```python
from icosa import Relation, StorageAnalysis, Times

ports = {
    "update": Relation("{ U[] -> Buffer[0] }"),
    "read": Relation("{ R[] -> Buffer[0] }"),
}
candidate = StorageAnalysis(ports).donation("update")
assert candidate is not None
assert candidate.required_orders() == Relation("{ R[] -> U[] }")
order = Times(Relation("{ R[] -> [0]; U[] -> [1] }"))
assert candidate.check(order).safe
```

Include every competing port, alias and completion event. Rebuild the
inventory when reads change. An unsafe result distinguishes a conflict
from a missing clock. Reuse the order to compare buffer layouts.

```python
from icosa import Relation, Reuse, Set, Times

clock = Relation("{ W[i] -> [3i]; R[i] -> [3i+4] }")
order = Times(clock)
writes = Set("{ W[i] : 0<=i<4 }")
reads = Relation("{ R[i] -> W[i] : 0<=i<4 }")
cells = Relation("{ W[i] -> M[0] : 0<=i<4 }")
failure = order.check_reuse(Reuse(writes, cells, reads))
assert failure.status == "read_conflict"
assert failure.witness is not None
ring = Relation("{ W[i] -> M[i % 2] : 0<=i<4 }")
assert order.check_reuse(Reuse(writes, ring, reads)).safe
```

See [storage proofs](../docs/storage-proofs.md) for the assumptions
behind in-place reads and eligible cleanups.

## Request controls

```python
from icosa import Context, Problem, Request

problem = Problem.parse("domain={A[i]:0<=i<8}\nnext={A[i]->A[i+1]}")
request = Request(limit=100_000, timeout_ms=10_000, context=Context(2))
schedule = request.run(problem.solve)
assert 0 < request.stats["total"] <= 100_000
```

`run` calls the function once and returns its result. All limits are
optional. The timeout starts at construction. Keep a reference to call
`request.cancel()` from another thread or inspect `request.stats` after
success or failure. Each request is single-use.
`Cancelled`, `Deadline` and `Limit` are separate exceptions.

A `Context` is a pool of workers. With one, `run` calls the function on the
pool. Use `Context(1)` to run serially, or omit it for the calling thread and
automatic parallelism. Requests can share a context freely.

### Bound algebra and operators

Operators such as `&`, `-`, `==` and `<=` take no keyword arguments.
`Request.run` places a sequence of operations under the same limit,
deadline and cancellation.

```python
from icosa import Request, Set

def uncovered():
    a = Set("{ A[i] : 0 <= i < 10 }")
    b = Set("{ A[i] : 0 <= i < 5 }")
    return (a - b).points() if b <= a else None

request = Request(limit=100_000, timeout_ms=2000)
assert request.run(uncovered) == [("A", [i]) for i in range(5, 10)]
assert request.stats["parse"] > 0
```

Parsing, operators, counting, scheduling and diagnostics inside the
function all charge the request. A request cannot nest or run twice.
Call `Case.solve` and `rank` outside `run` because each starts its own request.

- A `budget=` argument stays a local allowance. `try_is_subset` still
  returns `None` and `analyze_cycle` still reports `"inconclusive"` while
  the request continues. The request limit wins a tie.
- A spent request limit, the deadline and cancellation raise at the
  operation that notices them. If the function catches that exception and
  returns, `run` raises it again.
- Any exception the function raises propagates unchanged.
- The request follows the thread that calls the function. Threads started
  by the function and generators consumed after `run` returns are outside it.

Long calls release the GIL, so another thread can call `request.cancel()`.
On the main thread, Ctrl-C stops a search, count, enumeration, closure or check
and raises `KeyboardInterrupt`. Operators such as `-` and `&` finish first.
Inside `Request.run` it cancels a request that has a `Context`, and the function
stops at its next call into Icosa. Without a context, Ctrl-C waits for the end of
the current call. Under a request, witness
searches run serially so that work counts stay deterministic.

`Request(workspace_limit=64 << 20)` allows 64 MiB of
[dense solver workspace](../docs/configuration.md#solver-workspace).
Read `request.peak_workspace_bytes` after the call. On a workspace limit,
`Limit` reports `requested_bytes` and `available_bytes`.

## Schedule goals

```python
from icosa import Goals, Problem, Solver

problem = Problem.parse("domain={A[i]:0<=i<4;C[i]:0<=i<4}\ndata={A[i]->C[i]}")
goals = Goals().parallel({"data": 1}).tie_break(["A", "C"])
result = problem.solve(Solver.pluto(goals=goals, fusion="auto"))
for band in result.bands():
    print(band.levels, band.permutable, band.coincident)
```

The parallel tier favors zero distance on the required data rule.
The dependence remains mandatory. Use `lifetime` with a required release
rule to minimize the worst gap to that release.
`coincident` has one flag per level: no required pair advances there first.
Fusion accepts `"auto"`, `"joint"` and `"separate"`.

## Finite memory plans

Measure the execution you chose with `plan.memory(buffers)`. Here each
producer writes 64 bytes. Reading the first output before the second
producer runs lets both use one slot.

```python
from icosa import Goals, Problem, Solver

p = Problem.parse("domain={P[]; Q[]; R[]; S[]}\nread={P[]->R[]; Q[]->S[]}")
buffers = {"P": (64, ["read"]), "Q": (64, ["read"])}
plan = p.solve(Solver.pluto(goals=Goals().tie_break(["P", "R", "Q", "S"]))).instantiate()
assert plan.memory(buffers).peak_bytes == 64
other = p.solve(Solver.pluto(goals=Goals().tie_break(["P", "Q", "R", "S"]))).instantiate()
assert other.memory(buffers).peak_bytes == 128
```

The plan retains its parameter values, event order and checked read pairs.
You can change sizes, read declarations or `budget_bytes` without solving
or enumerating again. A budget violation leaves the plan unchanged.

To search for an order with lower memory usage, call `problem.memory_plan`.

```python
from icosa import Problem

p = Problem.parse("domain={A[i]:0<=i<8;B[i]:0<=i<8}\nread={A[i]->B[i]}")
buffers = {"A": (128, ["read"])}
out = p.memory_plan(buffers)
assert out.peak_bytes == out.reserved_bytes == 128
assert out.capacities == [128]
assert out.steps[0] == [(("A", [0]), 0)]
serial = p.linearize()
assert serial.memory(buffers).peak_bytes == 1024
```

Each declaration pairs bytes per output with the names of all required
rules that read it. Each event in a step has a point and its output slot
or `None`. Pass concrete parameters as the second argument. Buffer sizes
can be positive integers or expressions over these parameters.

`memory_plan` always compares serial orders. To measure the schedule of a
solver, use `p.solve(solver).instantiate(params).memory(buffers)`.
By default `instantiate` allows 10,000 instances and pairs. The searches
allow 100,000. Pass `limit` to change either bound.

```python
from icosa import Problem, param

p = Problem.parse("domain=[N]->{A[i]:0<=i<N;B[i]:0<=i<N}\nread=[N]->{A[i]->B[i]}")
buffers = {"A": (16 * param("N"), ["read"])}
out = p.memory_plan(buffers, {"N": 8}, budget_bytes=128)
assert out.capacities == [128]
```

Both search and measurement enforce `budget_bytes` on the sum of slot capacities.
`MemoryBudget` reports the smallest `reserved` size tried and the
requested `budget` in bytes. The search
is heuristic. `Limit` still signals a work or enumeration limit.
See the [model assumptions](../docs/memory.md#finite-memory-plans).

## Lowering

```python
from icosa import Problem

problem = Problem.parse("domain=[N]->{A[i]:0<=i<N}\nnext={A[i]->A[i+1]}")
result = problem.solve()
source = result.rust(context={"N": 32})
assert "pub fn run" in source
assert result.loops()
```

Both calls lower the same checked schedule without a search. `context` fixes
parameters or states facts about them, such as `Set("[N] -> { : N mod 4 = 0 }")`.

`loops` shows the same program as pseudocode with inclusive bounds. It
writes `t` for time, `x` for statement coordinates, `q` for floors and `$`
for parameters.

A `Shape` controls the form of the loops. It never changes the order.

```python
import icosa
from icosa import Edit, Form, Loops, Problem, Shape

problem = Problem.parse("domain=[N]->{A[i]:0<=i<N}\nnext={A[i]->A[i+1]}")
tiled = problem.solve().edit([Edit.tile([32])])
full = tiled.whole(1)
inner = Loops.at(1).within(full)
shape = Shape().cut(full).form(inner, Form.unroll(4)).need(inner, "fixed")
nodes = tiled.loop_tree(shape=shape)
assert "for t4 in [0, 7]" in str(nodes[0])

shape = Shape().form(Loops.at(1), Form.mark("tile"))
host, kernels = icosa.outline(tiled.loop_tree(shape=shape), "tile")
assert "pub fn run" in icosa.rust(host) and "pub fn run" in icosa.rust(kernels[0].body)
```

[Generate loops](../docs/loops.md) describes each request.

### Start with accesses

Supply the original schedule map and reads and writes. The
[range example](tests/test_access.py) checks all 36 results.

```python
from icosa import Accesses, Relation, Set, Times

domain = Set("{ W[]; R[] }")
access = Accesses(reads=Relation("{ R[] -> X[] }"),
                  must_writes=Relation("{ W[] -> X[] }"))
facts = access.analyze(domain, Times(Relation("{ W[] -> [0]; R[] -> [1] }")))
schedule = facts.problem().solve()
facts.check(schedule)
assert schedule.guarantees(facts.raw)
```

To analyze an order without times, use `analyze_order`. After an edit, pass
`schedule.times` to `analyze`. [Access semantics and limits](../docs/accesses.md).

## Inspect geometry and compute guarded values

`basic_pieces()` groups constraints by recursive tuple signature. Each group
contains the signature, ordered parameter names and conjunctions. Each
conjunction has optional local definitions and all guards. A guard records
its test, optional modulus and a linear form. Form terms identify the column
kind, position and coefficient. Use the original guards even for known locals.

`vertices()` uses the rational relaxation of a single flat affine conjunction
per space. A rational vertex can exist even when no integer point does.

```python
from fractions import Fraction
from icosa import QuasiPolynomial as Q, Set

line = Set("[N] -> { A[x] : 2x = N }")
assert line.vertices()[0].evaluate(N=1) == (Fraction(1, 2),)

domain = Set("{ A[i] : -5 <= i <= 4 }")
half = Q.constant(domain, 1, 2)
floor = Q.floor(domain, axes={0: 1}, divisor=2)
square = (floor - half) ** 2
assert square.evaluate([-3]) == Fraction(25, 4)
assert square.evaluate([5]) is None
assert square.minimum() == Fraction(1, 4)
```

Use `stride(axis)` for aggregate spacing and `fiber_stride(axis, keep)` for
a congruence relative to parameters and retained axes. Each returns pairs
of signature and result. A relative result holds the support, numerator,
denominator and step. A missing result indicates an empty space.

`schedule.groups()` returns paths, instance filters, branch kinds, bands,
marks and anchors. Pass a sequence of `Rewrite` operations to `rewrite()`
for an atomic edit. `loop_tree()` returns immutable instructions for the
same program as `loops()`. Binding and scan instructions define names
inside their bodies. A scan visits the sorted union of its guarded ranges
once per index. Each range holds ceiling lower bounds, floor upper bounds,
phase, step and guards. A call reads the coordinates x0 through x(arity−1).
