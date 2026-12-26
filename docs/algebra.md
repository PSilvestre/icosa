# Exact algebra

A `Set` describes integer points. A `Relation` describes pairs of points.
For a read, the arrow goes from the consumer to its input. Here two
consumers read the same input.

```rust
use icosa::{Relation, Set};

fn main() -> icosa::Result<()> {
    let reads: Relation = "{ C[i] -> P[i % 3] : 0 <= i < 8 }".parse()?;
    let consumers: Set = "{ C[0]; C[3] }".parse()?;
    let inputs = reads.image(&consumers)?;
    assert!(inputs.is_equal(&"{ P[0] }".parse()?)?);
    let readers = reads.preimage(&inputs)?;
    assert!(readers.is_equal(&"{ C[0]; C[3]; C[6] }".parse()?)?);
    Ok(())
}
```

`image` follows arrows forward. `preimage` finds **every** source that
reaches those targets. To keep the pairs themselves, use
`reads.restrict(&consumers, &inputs)?`.

Inside braces, `;` joins alternatives. After `:` write the constraints
on each alternative. `->` connects source and target tuples. Here `i % 3`
gives the remainder in `0..=2`. See [spaces and parameters](#spaces-and-parameters)
or [build the same query without strings](#build-the-same-query-without-strings).

- [Compare and simplify](#queries-on-sets-and-relations) sets and relations.
- [Count points and find bounds](#counts-and-bounds) for one or many inputs.
- [Propagate demand](#required-points-and-safe-domains) or [trace paths](#reachability) across reads.
- [Exchange constraints](#interchange) or [solve linear programs](#exact-linear-optimization).

## Build the same query without strings

```rust
use icosa::{Expr, algebra::{set, tuple}};

fn main() -> icosa::Result<()> {
    let i = Expr::var("i");
    let reads = tuple("C", [&i]).to(tuple("P", [&i % 3]), [i.ge(0), i.lt(8)])?;
    let consumers = set([tuple("C", [0]), tuple("C", [3])], [])?;
    let inputs = reads.image(&consumers)?;
    assert!(inputs.is_equal(&set([tuple("P", [0])], [])?)?);
    Ok(())
}
```

## Spaces and parameters

Use `Space::tuple` for a flat space and `Space::pair` for a wrapped one.
Both return `SpaceError` on invalid input. In an `icosa::Result` function,
`?` converts it to `Error::Invalid`.
`Space::PARAMETERS` represents a parameter-only set. An anonymous empty
tuple `[]` has its own space. `Name::number(12)` and `Name::text("n12")`
denote the same name. Numeric names sort by number before text names.
Text names sort by spelling. Icosa keeps each distinct spelling for the
life of the process. Use `Name::number(id)` for generated identifiers in
long-lived compilers. Coordinate aliases and existential variables stay local.
A name that is not an identifier is written as a JSON string, such as
`"my node"[i]`. ISL does not read quoted names.

Collect owned unions with `maps.into_iter().collect::<Relation>()` or
`sets.into_iter().collect::<Set>()`. Use `union_all` for borrowed inputs.

## Interchange

| Representation | Read or inspect | Write or rebuild |
|---|---|---|
| ISL integer text | `text.parse::<Set>()?` or `text.parse::<Relation>()?` | `to_string()` |
| [Basic pieces](../tests/algebra/interchange.rs) | `basic_views()` borrows coefficients. `BasicView::into_piece()` gives an owned piece. | `Relation::from_basic_spaces(&params, spaces)?` or the equivalent `Set` call |
| [Constraint matrices](../tests/algebra/matrices.rs) | `sparse_constraint_matrices(limits)?` | Export only |

Use `Space::parts()` to inspect wrapped tuples. Use `set.rebind(shape, &params)?`
or `map.rebind((source, target), &params)?` to restore labels on a single
space, including an empty one. `rebind` consumes its input. Preserve
flattened arity and coordinate order. Each existing parameter must appear
once. Additional unused parameters are allowed. Both `rebind` and
`align_params` return parameters in `Name` order.

Matrix columns run from the constant through parameters, inputs, outputs
and existential locals. Read `parameters()` for the parameter order.
Each row is an equality to zero or an inequality requiring a nonnegative
value. A space without pieces is empty. A piece without rows covers its
whole space and retains its width. Rows yield nonzero `(usize, Int)` pairs
in column order. The export charges `MatrixLimits { max_pieces, max_cells }`
for the full shape, including zero cells.

### Executable pieces

`explicit_pieces` writes each piece as a small program. Compute the `floors`
in order, test every guard, then read the output `values`. No existential
variable is left. Use it to emit code for a map or a membership test.

```rust
use icosa::{Relation, Values};

fn main() -> icosa::Result<()> {
    let map: Relation = "[N] -> { A[i] -> B[floor(i/2), i + N] : i >= 0 }".parse()?;
    let groups = map.explicit_pieces()?;
    let (_, pieces) = &groups[0];
    let params = Values::from([("N".into(), 2.into())]);
    assert_eq!(pieces[0].evaluate(&[7.into()], &params)?, Some(vec![3.into(), 9.into()]));
    assert_eq!(pieces[0].evaluate(&[(-1).into()], &params)?, None);
    Ok(())
}
```

`algebra::Index::terms(&form)` reads the variables of a form as coordinates,
floors and parameters. Pieces can overlap where a set does or where their
outputs agree. If a piece allows several outputs for one input, the call
returns `Error::Unsupported`. Take `lex_min` first to select one.

### Piecewise functions

`Piecewise::try_from` checks that each input maps to at most one output.
A missing value is allowed. To number tiles in blocks of four starting
at a parameter `K`, add two functions on the same spaces.

```rust
use icosa::{Point, Relation, Values, algebra::Piecewise};

fn main() -> icosa::Result<()> {
    let tile = Piecewise::try_from("{ A[i] -> Tile[floor(i/4)] : i >= 0 }".parse::<Relation>()?)?;
    let offset = Piecewise::try_from("[K] -> { A[i] -> Tile[K] }".parse::<Relation>()?)?;
    let lookup = tile.add(&offset)?.prepare()?;
    let params = Values::from([("K".into(), 3.into())]);
    assert_eq!(lookup.evaluate(&Point::new("A", [9]), &params)?, Some(Point::new("Tile", [5])));
    assert_eq!(lookup.evaluate(&Point::new("A", [-1]), &params)?, None);
    Ok(())
}
```

`add`, `sub`, `min` and `max` keep inputs where both functions have a value
in the same output space. Addition and subtraction act coordinate by
coordinate. Min and max select one whole tuple in lexicographic order.
`scale` multiplies by an integer. Use `restrict` to filter inputs and
`f.then(&g)` to compute `g(f(x))`.

For one query, use `evaluate` directly. For many queries, `prepare` extracts
the guards and expressions once per pair of spaces. If extraction is
inconclusive, queries for that pair still use the exact relation. Use
`graph()` on the original function to borrow its relation. See also the
[Python example](../python/README.md#evaluate-a-piecewise-function).

## Queries on sets and relations

In Rust, `a == b` compares the stored representation, including parameter
declarations. Use `a.is_equal(&b)?` to compare points or pairs, and
`a.is_subset(&b)?` for inclusion. [Python](../python/README.md#compare-many-sets-or-relations)
uses `==` and `<=` for these mathematical comparisons.

| Goal | Call | Guarantee |
|---|---|---|
| Drop redundant pieces cheaply | `a.coalesce()` | Same points. A bounded syntactic check can miss redundancies. |
| Remove implied constraints and merge pieces | `a.simplify()?` | Same points, including holes. |
| Drop tests guaranteed by the caller | `a.gist(&context)?` | Same points inside the context only. |
| Fill holes in a convex region | `a.integer_hull()?` | May add points. For example, the hull of `{ A[0]; A[2] }` includes `A[1]`. |

`affine_hull()` on a set or relation keeps the affine equalities shared by
its integer points. For two distinct points in the plane it returns every
integer point on their line, including points beyond the segment.
Both hull operations preserve tuple identities.

`set.stride(axis)` gives the smallest arithmetic progression containing the
values of that coordinate in each space, or reports an empty or fixed axis.
Holes are possible. With unbound parameters this includes all bindings.
`set.fiber_stride(axis, keep)` instead gives one congruence relative to
the parameters and retained coordinates. On its support the offset is
`numerator / denominator`. A zero step means the offset is the value.
For `x = N + 4i`, the aggregate step is one and the relative step is four.
Individual fibers can have stronger congruences.

The hull treats parameters as coordinates and works per tuple space.
Bind parameters first for a hull at one input. To keep an exact answer,
use the hull only after proving `hull.is_subset(&a)?`.

`Relation::lex_min` and `lex_max` return symbolic partial functions. An
empty fiber has no value. A nonempty fiber without an extremum yields
`Error::Unbounded`. `first` and `last` leave such a fiber out. A piece without
an extremum matters only where no other piece has a better output.
`Set::lex_min`, `count` and `sum` take fixed parameter values.
`map.hull()?` returns a `Hull`. Its `lower` and `upper` hold one function of the input
for each output axis, and `exact` tells whether the box that they span is the
relation itself.

| Question | Query |
|---|---|
| Can an instance map to itself? | `map.has_fixed_point()?` respects tuple names, arities and wrapping. |
| Which axes always agree? | `map.equal_coordinates(&[(1, 0), (0, 1)])?` tests each index pair across all pieces and parameter values. |
| Do mapped endpoints satisfy a test anywhere? | `edge.image_intersects(&source, &target, &test)?` avoids materializing the image. |
| Are both endpoints mapped for every edge? | `edge.domain()?.is_subset(&source.domain()?)?`, and the same for `edge.range()?` and `target`. |
| Which writes can reach a read? | `Flow::compute` finds possible and definite last writers under a strict total order. `Flow::partial` handles unordered events and kills. |

### Repeated comparisons

Prepare operands once when comparing the same sets or relations many times.

```rust
use icosa::{Set, runtime::with_budget};

fn main() -> icosa::Result<()> {
    let a = "{ A[i] : 0 <= i < 10 }".parse::<Set>()?.prepare_comparison(256)?;
    let b = "{ A[i] : 5 <= i < 10 }".parse::<Set>()?.prepare_comparison(256)?;
    assert!(!a.is_equal(&b)?);
    assert!(b.is_subset(&a)?);
    let answer = with_budget(32, || b.is_subset(&a))?;
    assert_eq!(answer, Some(true));
    Ok(())
}
```

Preparation takes ownership. Borrow the original with `as_ref()`. Icosa
computes the last coordinate's range over all parameter values in each
inhabited space. For relations it prefers the last output coordinate.
A mismatch can disprove equality, and a range outside the other can disprove
inclusion. Overlapping ranges, holes and unfinished preparation still get
the ordinary exact check whenever the ranges cannot decide.

Each endpoint is attained. For example, `{ A[i] : 1 <= i <= 10 and i % 2 = 0 }`
has range 2 to 10. The full interval from 2 to 10 has the same range,
but the exact comparison detects the missing odd points.

Use `runtime::with_budget` around any fallible query to limit charged work.
`None` means the local allowance ran out. For `axis_range`, `Some(None)`
means the set is empty. The outer `Request` counts attempted work and
its errors propagate, including when both limits coincide.

## Counts and bounds

For one binding, call `count`. For many bindings, prepare a symbolic
`cardinality` or `AxisBounds` once. Work depends on the
shape of the constraints, and rarely on the size of the answer. See
[what to expect](counting.md#what-to-expect).

```rust
use icosa::{Set, Values, algebra::AxisBounds};

fn main() -> icosa::Result<()> {
    let rows: Set = "[N] -> { A[i] : 0 <= i < N }".parse()?;
    let four = Values::from([("N".into(), 4.into())]);
    assert_eq!(rows.count(&four)?, 4.into());
    let bounds = AxisBounds::new(&rows, 0)?;
    let limits = bounds.evaluate("A".into(), &four)?;
    assert_eq!(limits, Some((Some(0.into()), Some(3.into()))));
    let zero = Values::from([("N".into(), 0.into())]);
    assert_eq!(bounds.evaluate("A".into(), &zero)?, None);
    Ok(())
}
```

A fiber is the set of points at one parameter binding. The bounds are
inclusive. Outer `None` means the fiber is empty.
An endpoint of `None` means that side is unbounded. To find the range over
**all** parameter values, use `rows.axis_range(0)?`.

Use `bind` on a set or relation to specialize several parameters together.
Omitted parameters remain symbolic. Unused bindings are ignored.
To keep parameters and add assumptions
instead, use `set.assuming(&context)?` with a context such as
`[N] -> { [] : N >= 1 }`.

```rust
use icosa::{Set, Values};

fn main() -> icosa::Result<()> {
    let tiles: Set = "[N,W,P] -> { A[i] : 0 <= i < N and i < W + P }".parse()?;
    let fixed = Values::from([("N".into(), 8.into()), ("W".into(), 3.into())]);
    let tile = tiles.bind(&fixed)?;
    assert_eq!(tile.count(&Values::from([("P".into(), 1.into())]))?, 4.into());
    Ok(())
}
```

## Symbolic counts

Count distinct outputs for each input by lifting the input coordinate into
a fresh parameter. Here `i = 3` reaches four points.

```rust
use icosa::{Relation, Values};

fn main() -> icosa::Result<()> {
    let map: Relation = "{ A[i] -> B[j] : 0 <= j <= i }".parse()?;
    let counts = map.fibers(&["k".into()])?.cardinality()?;
    let params = Values::from([("k".into(), 3.into())]);
    assert_eq!(counts.evaluate(&params)?, 4.into());
    Ok(())
}
```

A fiber needs one input space and one fresh name per coordinate. Absent
keys count as zero. For a concrete table grouped by trailing coordinates,
use `set.histogram`. For heterogeneous inputs, `map.by_source()?` splits
the relation by source space and preserves the parameter declarations.

`map.wrap()?` turns pairs into points. A count of `map.range()?` measures
distinct destinations. A count of `map.wrap()?` measures distinct pairs.
For example, two tiles that both read the same value contribute one
destination and two pairs. `set.unwrap()?` reverses the conversion for
anonymous pair spaces. Use `Wrapped::unwrap` when you also need to check
the result against the original relation.

- `AxisBounds::new(&set, axis)?` computes both inclusive bounds.
- `set.cardinality()?` returns a reusable count by parameter.
- `set.moment(&[0, 1])?` sums products of two coordinates.
- `set.weighted(&costs)?` sums one scalar weight per point.

Existential witnesses never add multiplicity. For example, the first
collision in `1009*x + 1013*y` has two representations and adds one point.

```rust
use icosa::{Set, Values};

fn main() -> icosa::Result<()> {
    let set: Set = "[N]->{T[i]:0<=i<=N and exists(x,y: x>=0 and y>=0 and i=1009*x+1013*y)}".parse()?;
    let count = set.cardinality()?;
    let p = Values::from([("N".into(), 1_000_000_000_000_i64.into())]);
    assert_eq!(count.evaluate(&p)?, 999_999_489_953_i64.into());
    Ok(())
}
```

For one affine form and one modulus, distinct residues are disjoint.
Counting can sum them directly or subtract the excluded residues from
the whole domain. For a remainder with a unique quotient, counting first
removes the quotient within each clause. With at most two counted
coordinates, this avoids adding a lattice dimension for each exclusion.

Use `evaluate` for repeated queries. Inspecting polynomial terms can expand
a factored product. Large periods, projections and overlapping parameter
regions can take unbounded time. Bound the work with a `Request` or
`runtime::with_budget`.
See [counting examples](../tests/relations/counts.rs) and
[how counting works](counting.md).

### Arithmetic on guarded values

`QuasiPolynomial` represents a rational expression on an integer set.
Construct constants or floors with `LinearForm` columns in parameter and
input order. Arithmetic intersects domains. Restriction removes values,
`extend_zero` adds zero values and `union` requires disjoint domains.
`from_count` retains the total count, including zero outside its pieces.

`QuasiFold::min` and `max` choose among defined values at each point.
With no defined candidate the result is absent. The separate `minimum` and
`maximum` queries enumerate a bounded domain at fixed parameters up to a
point limit. Use a request to limit arithmetic and solver work.

## Required points and safe domains

Use a tuple space per node. A read maps each reader instance to zero or
more source instances. Put branch conditions on the read. `Scope::new`
prepares the declared guards once for repeated `restrict` and `image`
queries. For a single graph,
use `Demand::new(&domains, &reads)?`. For several graphs, share a scope
with `Demand::from_scope`. Each graph keeps its own read parameters.
Demand rejects undeclared tuple spaces even when the read is empty.
Within declared spaces it clips both endpoints to their domains. For
example, `X[0] -> X[-1]` drops out of both read graphs below.

```rust
use icosa::algebra::{Demand, Scope};

fn main() -> icosa::Result<()> {
    let domains = "{ Y[i]: 0<=i<8; X[i]: 0<=i<8 }".parse()?;
    let logical = "{ Y[i]->X[i]: i!=2; X[i]->X[i-1] }".parse()?;
    let physical = "{ Y[i]->X[i]: i!=2; Y[2]->X[7]; X[i]->X[i-1] }".parse()?;
    let scope = Scope::new(&domains)?;
    let graph = Demand::from_scope(&scope, &logical)?;
    let needed = graph.solve(&"{ Y[1]; Y[3] }".parse()?, 10_000)?;
    assert!(needed.is_exact());
    let sparse = needed.validate(needed.points(), &physical)?;
    assert!(sparse.is_equal(&"{ Y[1]; Y[3]; X[i] : 0 <= i < 4 }".parse()?)?);
    let boxed = needed.boxed(|_, _| false)?;
    let safe = needed.validate(&boxed, &physical)?;
    assert!(safe.is_equal(&"{ Y[i] : 1 <= i <= 3; X[i] : 0 <= i < 8 }".parse()?)?);
    Ok(())
}
```

Here the logical reads require `X[0..=3]`. Boxing fills the gap at
`Y[2]` and its physical read requires `X[7]`. Validation restores the
full X domain and checks its reads again. Return true from the boxing
predicate to keep an axis unconstrained by demand.

`validate` rejects candidates that exclude demand or exceed a declaration.
It scopes physical reads to the original declarations. Supply every
physical read that must stay safe.

For repeated queries keep the graph and change the seed set. To analyze
a subgraph, call `graph.within(keep)?` and seed it with the image of
boundary reads from outside. Only paths inside the subgraph count.
Use `Name::number` to label compiler nodes without generating strings.

`solve` intersects seeds with the declarations, then propagates through
strongly connected components in reader-to-source order. Only new points
travel around a cycle. Eliminating intermediate spaces exposes return
paths, including loops reached after the first wave. Proved translations
can skip iterations whenever new points enter a loop. Ordinary edges
still propagate if an optional path proof hits a solver cap. The search
allowance applies separately to each active cycle component. Use a
`Request` for the whole query.

Check `is_exact()` before interpreting membership as necessity.
`status(space)` distinguishes exact nonempty demand, proven emptiness,
a full declaration retained after local exhaustion (`Unknown`) and a
possible overestimate propagated from it (`Cover`). In every case
`points()` contains all logical demand. Failures during ordinary propagation
and enclosing request limits propagate as errors.

## Reachability

Paths have positive length and share one parameter binding across all edges.

| Query | Result |
|---|---|
| `Closure::try_has_cycle(&edges, budget)?` | Whether any path returns to its starting point |
| `Closure::try_exact(&edges, budget)?` | The exact reachability relation |
| `Closure::try_between(&edges, retain, budget)?` | Paths between retained spaces with all internal vertices outside those spaces. The predicate receives a `&Space`. |

These queries return `None` when their search budget runs out. An empty
relation or `Some(false)` is conclusive. Solver errors and
[request limits](scheduling.md#limit-one-request) propagate. The budget counts
pieces, compositions and comparisons, in the same unit for every query here.
Steps that move by constant offsets, such as a stencil, have a closed form.
Icosa uses it after a proof that it holds every path and nothing else.

`Closure::compute(&edges, budget)?.into_parts()` returns a relation and an
exactness flag. If the budget runs out, the relation is a cover: it contains
every path. Absence rules out a path, while membership may be a false
positive. If each edge increases lexicographically, so does each pair of the
cover, which proves that there is no cycle.

`edges.powers(budget)?` keeps the path length in a relation of the form
`[k] -> [source -> target]`. Lengths are positive. When the result is exact,
take the image of a singleton length and unwrap it to obtain the same pairs
as `edges.power(k)?`. If the budget runs out, the result is a cover too and
may include spurious pairs. Check `is_exact()` before using it
as evidence of a path.

## Exact linear optimization

- `Matrix` provides Hermite and Smith normal forms, unimodular transforms,
  integer kernels and Diophantine solving.
- `RationalSet` reads closed ISL `rat:` tuples. For example, `{ rat: [i] : 2i = 1 }`
  contains ½. Use `pieces()` to inspect polyhedra or `integer_points()` to
  restrict them to the lattice.
- `Polyhedron` supports affine images, redundancy removal, generators and
  Farkas cones. Use `is_bounded()?`, `lattice_count()?` or `integer_hull()?`
  to query the region, and `minimize_integer(&objective)?` for the least value
  of a linear form over its integer points.
- `Simplex` supports incremental constraints and rational maximization. A row
  `[a, b, c]` means `a*x + b*y + c >= 0`. An objective omits the constant.
