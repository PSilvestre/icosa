mod comparison;
mod counts;
mod extrema;
mod parity;
mod piecewise;
mod probes;
mod reachability;
#[path = "../support/mod.rs"]
mod support;

use icosa::{
    Affine, Builder, Error, Expr, Int, Name, Point, Problem, Relation, Request, Result, Rule, Set,
    Solver, Space, Values,
    algebra::{Tuple, Wrapped, set, tuple},
    optimization::Polyhedron,
    runtime::{Limit, Work},
    schedule::Kind,
};
use std::ops::RangeInclusive;
use support::{same, stops};

fn at<const N: usize>(values: [(&str, impl Into<Int>); N]) -> Values {
    values.into_iter().map(|(name, value)| (name.into(), value.into())).collect()
}

/// The points of a box that satisfy `keep`, in lexicographic order.
fn grid<const N: usize>(
    axes: [RangeInclusive<i64>; N],
    keep: impl Fn([i64; N]) -> bool,
) -> Vec<[i64; N]> {
    let mut points = vec![[0; N]];
    for (k, axis) in axes.into_iter().enumerate() {
        let extend = |mut point: [i64; N], x| {
            point[k] = x;
            point
        };
        points = points.iter().flat_map(|&p| axis.clone().map(move |x| extend(p, x))).collect();
    }
    points.retain(|&point| keep(point));
    points
}

fn poly<const N: usize>(rows: &[[i64; N]]) -> Result<Polyhedron> {
    Polyhedron::new(N - 1, rows.iter().map(|row| row.map(Int::from).to_vec()).collect())
}

#[test]
fn uniqueness_compares_whole_endpoints_at_shared_parameters() -> Result<()> {
    for (text, single, injective) in [
        ("{ }", true, true),
        ("{ A[] -> B[]; C[] -> B[] : false }", true, true),
        ("{ A[i] -> B[i]; A[i,0] -> B[i] }", true, false),
        ("{ A[i] -> B[i]; C[i] -> B[i,0] }", true, true),
        ("{ [A[i] -> B[i]] -> X[i]; [A[i] -> C[i]] -> X[i] }", true, false),
        ("[N] -> { A[i] -> T[i] : i<N; B[j] -> T[j+1] : j>=N-1 }", true, true),
        ("[N] -> { A[i] -> T[i] : i<=N; B[j] -> T[j+1] : j>=N-1 }", true, false),
        ("{ A[i] -> B[floor(i/3)] }", true, false),
        ("{ A[i] -> T[0,i]; B[i] -> T[1,i]; C[i] -> T[2,i] }", true, true),
        ("{ A[i] -> T[0,i]; B[i] -> T[1,i]; C[i] -> T[1,j] : j=i+1 }", true, false),
        ("{ A[i] -> T[0,i]; B[i] -> T[t,i] : t<=0; C[i] -> T[2,i] }", false, false),
        ("{ A[i,0] -> T[i,0]; B[i,0] -> T[i,1]; C[i,1] -> T[i,1] }", true, false),
        ("{ A[i] -> B[i,j] : i<=j<=i+1 }", false, true),
        ("{ A[i] -> B[i,j] }", false, true),
        ("[N] -> { A[i] -> B[j] : N<=i<=j<=N }", true, true),
        ("{ A[i] -> B[j,k] : i<j and j<0 and i>=0 }", true, true),
        ("{ A[i] -> B[j] : exists t : i<=t<=i+1 and j=t }", false, false),
        ("{ A[i] -> B[i,0]; A[i] -> B[i,1] }", false, true),
        ("{ A[i] -> B[i]; A[i] -> B[i+1] }", false, false),
        ("{A[i]->B[i]: i>=0; A[i]->C[i]:i<=0}", false, true),
        ("{A[i]->B[i]:i>0;A[i]->C[i]:i<=0}", true, true),
        ("{[i] -> [x,y] : 0<=x<7 and 0<=y<5 and (x-y)%7=0 and (i-y)%5=0}", true, false),
        ("{ [i] -> [x,y] : 0<=x<=7 and 0<=y<5 and (x-y)%7=0 and (i-y)%5=0 }", false, false),
    ] {
        let r: Relation = text.parse()?;
        assert_eq!(r.is_single_valued()?, single, "{text}");
        assert_eq!(r.is_injective()?, injective, "{text}");
        assert_eq!(r.reverse().is_single_valued()?, injective, "{text}");
        assert_eq!(r.reverse().is_injective()?, single, "{text}");
    }
    Ok(())
}

#[test]
fn common_equalities_prove_uniqueness_without_search() -> Result<()> {
    let r: Relation = "[N] -> { A[i] -> B[j] : 2j=3i+N and i<0;
                               A[i] -> B[j] : 2j=3i+N and i>5 }"
        .parse()?;
    assert!(Request::new(Some(0), None).run(|| Ok(r.is_single_valued()? && r.is_injective()?))?);
    let many: Relation = "{ A[i] -> B[j] : 0<=i-j<=1 }".parse()?;
    stops(0, || many.is_injective());
    Ok(())
}

#[test]
fn large_unions_compare_only_compatible_equalities() -> Result<()> {
    let rows = (0..257).map(|i| format!("A[{i}+N]->B[{i}]")).collect::<Vec<_>>().join(";");
    let map: Relation = format!("[N] -> {{ {rows} }}").parse()?;
    assert!(map.is_single_valued()?);
    assert!(map.is_injective()?);
    let split = map.union(&"[N] -> { A[256+N]->B[257] }".parse()?);
    let collision = map.union(&"[N] -> { A[257+N]->B[256] }".parse()?);
    assert!(!split.is_single_valued()?);
    assert!(!collision.is_injective()?);
    Ok(())
}

#[test]
fn fixed_points_require_matching_tuple_spaces_and_coordinates() -> Result<()> {
    assert!(!Relation::default().has_fixed_point()?);
    for (text, expected) in [
        ("{ A[i] -> A[i] : false }", false),
        ("{ A[i] -> B[i]; A[i] -> A[i,0] }", false),
        ("{ A[i] -> A[i+1]; B[] -> C[]; Z[] -> Z[] }", true),
        ("{ [i] -> [i] }", true),
        ("{ [A[i] -> B[j]] -> [A[i] -> C[j]] }", false),
        ("{ [A[i] -> B[j]] -> [A[i,j] -> B[]] }", false),
        ("{ W[A[i] -> B[j]] -> V[A[i] -> B[j]] }", false),
        ("{ W[A[i] -> B[j]] -> W[A[j] -> B[i]] : i<j }", false),
        ("{ W[A[i] -> B[j]] -> W[A[j] -> B[i]] }", true),
        ("[N] -> { A[i,j] -> A[i+N,j+N-1] }", false),
        ("[N] -> { A[i] -> A[j] : i+j=N and N%2=1 }", false),
        ("[N] -> { A[i] -> A[i+N-3] : N>=3 }", true),
        ("{ A[i,j] -> A[u,v] : i - u + j + v = 4 }", true),
        ("{ A[i,j] -> A[u,v] : i - u + j + v = 5 }", false),
    ] {
        assert_eq!(text.parse::<Relation>()?.has_fixed_point()?, expected, "{text}");
    }
    Ok(())
}

#[test]
fn fixed_points_test_only_supplied_pairs_and_propagate_errors() -> Result<()> {
    let edges: Relation = "{ A[0] -> A[1]; A[1] -> A[0] }".parse()?;
    assert!(!edges.has_fixed_point()?);
    let paths = icosa::algebra::Closure::try_exact(&edges, 64)?.unwrap();
    assert!(paths.has_fixed_point()?);
    stops(0, || paths.has_fixed_point());
    Ok(())
}

#[test]
fn composition_keeps_competing_output_definitions_and_guards() -> Result<()> {
    let first: Relation = "[P]->{ A[i,j]->B[x,y]: x=i+P and x=j and y=2i-j and y>=0 }".parse()?;
    let next: Relation = "[N]->{ B[x,y]->C[x-y]: x<N; B[x,y]->D[y]:x>=N }".parse()?;
    let composed = first.then(&next)?;
    assert_eq!(composed.parameters(), ["N", "P"].map(Name::from));
    let expected = "[P,N]->{ A[i,j]->C[2P]: j=i+P and i>=P and j<N;
                             A[i,j]->D[i-P]: j=i+P and i>=P and j>=N }";
    same(&composed, expected)
}

#[test]
fn guarded_translations_preserve_wide_coefficients_and_matrix_limits() -> Result<()> {
    use icosa::algebra::MatrixLimits;
    let shift: Relation = "[P] -> { A[i,j] -> B[i+18446744073709551616,j-2] : i>=P }".parse()?;
    let use_site: Relation = "[Q,P] -> { B[x,y] -> C[3x-y+P] : y!=5 and x>=Q;
                                          B[x,y] -> D[] : false }"
        .parse()?;
    let result = shift.then(&use_site)?;
    let expected: Relation = "[P,Q] -> { A[i,j] -> C[3i-j+P+55340232221128654850] :
        i>=P and j!=7 and i+18446744073709551616>=Q; A[i,j] -> D[] : false }"
        .parse()?;
    assert_eq!(result.parameters(), ["P", "Q"].map(Name::from));
    let limits = MatrixLimits { max_pieces: 2, max_cells: 128 };
    assert_eq!(
        result.sparse_constraint_matrices(limits)?,
        expected.sparse_constraint_matrices(limits)?
    );
    assert_eq!(
        result.sparse_constraint_matrices(MatrixLimits { max_pieces: 1, ..limits }),
        Err(Error::Limit(Limit::Argument("matrix pieces")))
    );
    assert_eq!(
        result.sparse_constraint_matrices(MatrixLimits { max_cells: 1, ..limits }),
        Err(Error::Limit(Limit::Argument("matrix cells")))
    );
    Ok(())
}

#[test]
fn shifted_guards_distinguish_permutations_and_exact_complements() -> Result<()> {
    let shift: Relation = "{ A[i,j] -> B[i+1,j-1] : 2i-3j>=0 }".parse()?;
    let guard: Relation = "{ B[x,y] -> C[] : 2x-3y<5 }".parse()?;
    assert_eq!(shift.then(&guard)?.piece_count(), 0);
    let identity: Relation = "{ B[x,y] -> C[x,y] : 2x-3y<5 }".parse()?;
    assert!(shift.then(&identity)?.is_empty()?);
    let swap: Relation = "{ A[i,j] -> B[j+1,i-1] : 2i-3j>=0 }".parse()?;
    same(&swap.then(&identity)?, "{ A[i,j] -> C[j+1,i-1] : 2i-3j>=0 and 2j-3i<0 }")
}

#[test]
fn composition_keeps_local_witnesses_independent_and_free_outputs_existential() -> Result<()> {
    let first: Relation = "{ A[i]->B[i+1]: i%2=0 }".parse()?;
    let next: Relation = "{ B[j]->C[j+2]: j%3=1 }".parse()?;
    same(&first.then(&next)?, "{ A[i]->C[i+3]: i%6=0 }")?;
    let partial: Relation = "{ A[i]->B[i,j]: i<=j<=i+1 }".parse()?;
    let project: Relation = "{ B[x,y]->C[y-x] }".parse()?;
    same(&partial.then(&project)?, "{ A[i]->C[d]:0<=d<=1 }")
}

#[test]
fn composition_absorbs_stronger_branches_and_keeps_incomparable_ones() -> Result<()> {
    let paths: Relation = "{ A[i]->B[j]: j>=i+2 and i>=0; A[i]->B[j]: j>=i;
                             A[i]->B[j]: j=i-3 }"
        .parse()?;
    let shift: Relation = "{ B[j]->C[j+4] }".parse()?;
    let result = paths.then(&shift)?;
    assert_eq!(result.piece_count(), 2);
    same(&result, "{ A[i]->C[k]: k>=i+4; A[i]->C[i+1] }")
}

#[test]
fn bounded_congruences_in_joins_keep_every_possible_multiple() -> Result<()> {
    let first: Relation = "{ A[i]->B[j]: 0<=i<=6 and 7<=j<=13 and (i-j)%7=0 }".parse()?;
    let second: Relation = "{ B[j]->C[k]: 0<=k<=13 and (j-k)%7=0 }".parse()?;
    let expected = "{ A[i]->C[i]: 0<=i<=6; A[i]->C[i+7]: 0<=i<=6 }";
    same(&first.then(&second)?, expected)?;
    same(&second.reverse().then(&first.reverse())?.reverse(), expected)
}

#[test]
fn clipping_overlapping_rectangles_preserves_the_tiled_triangle() -> Result<()> {
    let mut edges = Vec::new();
    let mut source = Vec::new();
    let mut target = Vec::new();
    for k in 0..56 {
        let bounds = format!("0<=i<={} and 0<=j<={k}", 55 - k);
        edges.push(format!("A[i,j]->B[i] : {bounds}"));
        source.push(format!("A[i,j] : {bounds} and exists(q: 0<=i-16*q<=15 and i-16*q!=1)"));
        target.push(format!("B[{k}]"));
    }
    let edges: Relation = format!("{{ {} }}", edges.join(";")).parse()?;
    let source: Set = format!("{{ {} }}", source.join(";")).parse()?;
    let target: Set = format!("{{ {} }}", target.join(";")).parse()?;
    let clipped = edges.restrict(&source, &target)?;
    let expected: Relation = "{ A[i,j]->B[i] : i>=0 and j>=0 and i+j<=55 and i%16!=1 }".parse()?;
    assert_eq!(clipped.pairs(&Values::new(), 2048)?, expected.pairs(&Values::new(), 2048)?);
    Ok(())
}

#[test]
fn chained_coverage_reuses_existential_witnesses_within_budget() -> Result<()> {
    let edge: Relation = "{
        A[i,u] -> B[j,t,v]: 0<=i<j<=24 and 0<=t<=15 and 0<=u<=31 and 0<=v<=31;
        A[i,u] -> B[i,t,v]: 0<=i<=24 and 0<=t<=15 and 0<=u<=31 and 0<=v<=31
            and exists (q: 0<=t-15*q<=15 and 45*q>4*u-4*v)
    }"
    .parse()?;
    let source: Set = "{ A[i,u]: 0<=i<=24 and 0<=u<=31 }".parse()?;
    let target: Set = "{ B[j,t,v]: 0<=j<=24 and 0<=t<=15 and 0<=v<=31 }".parse()?;
    Request::new(Some(25_000), None).run(|| {
        let r = edge.restrict(&source, &target)?;
        let three = r.then(&r.reverse())?.then(&r)?.restrict(&source, &target)?;
        assert!(edge.is_subset(&three)?);
        assert!(!three.is_subset(&edge)?);
        Ok(())
    })
}

#[test]
fn subset_respects_independent_witnesses_and_free_parameters() -> Result<()> {
    let left: Set = "{ A[i]: exists (x: 0<=i-211*x<=2) }".parse()?;
    let right: Set = "{ A[i]: exists (x: 211<=i-211*x<=213) }".parse()?;
    assert!(left.is_equal(&right)?);
    let guarded: Set = "[N]->{ A[i]: exists (x: N<=i-211*x<=N+2) }".parse()?;
    assert!(!left.is_subset(&guarded)?);
    let union: Set = "{ A[i]: exists (x: 0<=i-211*x<=2); A[i]: i>=3 }".parse()?;
    assert!("{ A[i]: i>=0 }".parse::<Set>()?.is_subset(&union)?);
    assert!(!"{ A[i]: i>=-1 }".parse::<Set>()?.is_subset(&union)?);
    Ok(())
}

#[test]
fn hull_merges_neighbors_and_preserves_holes() -> Result<()> {
    let pieces: Set = "{A[i]: 0<=i<3 and i<15; A[i]:3<=i<=5; A[7]}".parse()?;
    let simple = pieces.simplify()?;
    assert_eq!(simple.piece_count(), 2);
    assert!(simple.is_equal(&pieces)?);
    let ctx: Set = "{A[i]:0<=i<7}".parse()?;
    let gist = pieces.gist(&ctx)?;
    same(&gist, "{A[i]:i<=5}")?;
    assert!(gist.intersection(&ctx)?.is_equal(&pieces.intersection(&ctx)?)?);
    Ok(())
}

#[test]
fn piecewise_parametric_lexicographic_minimum() -> Result<()> {
    let choices: Relation = "[N]->{A[i]->B[j,k]:j>=N and 2*j>=i and 0<=k<=3}".parse()?;
    assert!(!choices.is_single_valued()?);
    let f = choices.lex_min()?;
    for i in -5i32..6 {
        let input = Point::new("A", [i]);
        let output = f.evaluate(&input, &at([("N", -1)]))?;
        assert_eq!(output, Some(Point::new("B", [(-(-i).div_euclid(2)).max(-1), 0])));
    }
    Ok(())
}

#[test]
fn existential_and_serialization_keep_names_and_integer_semantics() -> Result<()> {
    let p: Set = "[_a0]->{S[i]: exists (u : i=3*u and u>=_a0)}".parse()?;
    same(&p, "[_a0]->{S[i]:i%3=0 and i>=3*_a0}")?;
    same(&p, &p.to_string())?;
    let r: Relation = "{A[i]->B[floor(i/3)]:i%2!=0; B[j]->C[j]}".parse()?;
    same(&r, &r.to_string())
}

#[test]
fn optional_intervening_write_only_affects_its_own_location() -> Result<()> {
    let reads: Relation = "{R[]->M[i]:0<=i<=2}".parse()?;
    let writes = "{W[0]->M[0];W[1]->M[1];W[2]->M[0]}".parse()?;
    let optional = "{W[3]->M[0]}".parse()?;
    let order = "{W[i]->W[j]:i<j;W[i]->R[]}".parse()?;
    let flow = icosa::algebra::Flow::compute(&reads, &writes, &optional, &order)?;
    let (must, may) = flow.projected()?;
    same(&must, "{W[1]->R[]}")?;
    same(&may, "{W[i]->R[]:1<=i<=3}")?;
    same(&flow.no_source, "{R[]->M[2]}")
}

#[test]
fn counts_progressions_without_scanning_their_volume() -> Result<()> {
    let lattice: Set =
        "{P[i,j]:-1000000000000<=i<=1000000000000 and i%6=1 and i%4=3 and 1<=j<=2}".parse()?;
    let params = Values::new();
    assert_eq!(lattice.count(&params)?, 333_333_333_332i64.into());
    let sparse: Set = "{P[i]:0<=i<=3000009 and i%1000003=0}".parse()?;
    assert_eq!(sparse.points(&params, 4)?.len(), 4);
    assert_eq!(sparse.sum(0, &params)?, 6_000_018.into());
    let overlap: Set = "{T[i,j]:0<=i<=j<=9 and j!=7; T[i,i]:0<=i<=9}".parse()?;
    let points = overlap.points(&params, 200)?;
    assert_eq!(overlap.count(&params)?, points.len().into());
    assert_eq!(overlap.sum(1, &params)?, points.iter().map(|p| &p.coordinates[1]).sum());
    Ok(())
}

#[test]
fn lexicographic_faces_discard_unbounded_tails() -> Result<()> {
    let set: Set = "{A[1,j]; A[0,j]:j>=4 and j%3=0}".parse()?;
    assert_eq!(set.lex_min(&Values::new())?, [Point::new("A", [0, 6])]);
    let unbounded: Set = "{A[0,j];A[1,0]}".parse()?;
    assert_eq!(unbounded.lex_min(&Values::new()), Err(Error::Unbounded));
    Ok(())
}

#[test]
fn large_floor_predicates_project_without_a_residue_expansion() -> Result<()> {
    same::<Space>(&"[T]->{P[i]:floor(i/1000003)>=T}".parse()?, "[T]->{P[i]:i>=1000003*T}")?;
    let c: Set = "{P[i,j]:i=1 and 500000*j<=i and i<=500000*j+1}".parse()?;
    let d: Set = "{P[i,j]:i=2 and 500000*j<=i and i<=500000*j+1}".parse()?;
    assert!(!c.project(1)?.is_empty()?);
    assert!(d.project(1)?.is_empty()?);
    Ok(())
}

#[test]
fn dense_integer_contradiction_uses_a_compact_feasibility_query() -> Result<()> {
    let set:Set="{[x,y,z]: -3<=x<=3 and -3<=y<=3 and -3<=z<=3 and 4*x+3*z+7>=0 and 2*x+3*y-z+5>=0 and 4*x+5*y+2*z-6>=0 and -x+5*y-z>=0 and -4*x-4*y-5*z-6>=0 and -2*x-y-2*z+2>=0 and -5*x-2*y-5*z-2>=0}".parse()?;
    assert!(set.is_empty()?);
    Ok(())
}

#[test]
fn coordinate_comparisons_keep_exact_integer_feasibility() -> Result<()> {
    use std::cmp::Ordering::{Equal, Greater, Less};

    let pairs: Relation = "[N] -> { A[i] -> B[j] : i <= N and N < j;
        C[i] -> D[j] : i % 2 = 1 and j % 2 = 0 and i <= j }"
        .parse()?;
    for (order, empty) in [(Less, false), (Equal, true), (Greater, true)] {
        let kept = pairs.compare(&[(0, 0, order)])?;
        assert_eq!(kept.is_empty()?, empty);
        assert_eq!(kept.sample()?.is_none(), empty);
    }
    let strict = pairs.compare(&[(0, 0, Less)])?;
    assert!(strict.is_equal(&pairs)?);
    assert!(strict.compare(&[(0, 0, Less)])?.is_equal(&strict)?);
    stops(0, || pairs.is_empty());
    Ok(())
}

#[test]
fn difference_constraints_handle_disconnected_cycles_and_wide_paths() -> Result<()> {
    let bad: Set = "{P[i,j,k]:i>=4 and j>=k+1 and k>=j}".parse()?;
    assert!(bad.is_empty()?);
    let step = i64::MAX;
    let path: Set = format!("{{P[i,j,k]: i=0 and j-i>={step} and k-j>={step}}}").parse()?;
    let (point, _) = path.sample()?.unwrap();
    assert_eq!(point.coordinates[2], Int::from(step) * 2);
    let big = Int::from(1) << 160usize;
    let wide: Set = format!("{{Q[i]:i>={big}}}").parse()?;
    assert!(!wide.is_empty()?);
    assert_eq!(wide.sample()?.unwrap().0, Point::new("Q", [big]));
    Ok(())
}

#[test]
fn lex_min_handles_negative_bounds_and_disconnected_components() -> Result<()> {
    let params = Values::new();
    let set: Set = "{P[i,j,k]:i>=j-3 and j>=-5 and k>=i+2}".parse()?;
    assert_eq!(set.lex_min(&params)?, [Point::new("P", [-8, -5, -6])]);
    let disconnected: Set = "{P[i,j,k]:i>=-8 and j>=k+1 and k>=j}".parse()?;
    assert_eq!(disconnected.lex_min(&params)?, []);
    for s in ["{P[i,j]:i>=-8}", "{P[i,j]:i=0 and j>=1;P[0,j]}"] {
        assert_eq!(s.parse::<Set>()?.lex_min(&params), Err(Error::Unbounded));
    }
    let scalar: Set = "{S[];T[]:0=1}".parse()?;
    assert_eq!(scalar.lex_min(&params)?, [Point::new("S", Vec::<i32>::new())]);
    Ok(())
}

#[test]
fn bind_specializes_points_and_pairs_without_losing_other_parameters() -> Result<()> {
    let active: Set = "[N,L,unused] -> { A[i] : L <= i < L+N }".parse()?;
    let shift: Relation = "[L] -> { A[i] -> B[i-L] }".parse()?;
    let values = at([("L", -3), ("extra", 5)]);
    let source = active.bind(&values)?;
    let map = shift.bind(&values)?;
    assert_eq!(source.parameters(), ["N", "unused"].map(Name::from));
    assert_eq!(map.parameters(), []);
    same(&map, "{ A[i] -> B[i+3] }")?;
    let image = map.image(&source)?;
    same(&image, "[N] -> { B[i] : 0 <= i < N }")?;
    assert!(image.is_equal(&shift.image(&active)?.bind(&values)?)?);
    let empty = image.bind(&at([("N", 0)]))?;
    assert!(empty.is_empty()?);
    assert_eq!(empty.parameters(), [Name::from("unused")]);
    Ok(())
}

#[test]
fn ordered_parameters_survive_algebra_and_empty_results() -> Result<()> {
    let r: Relation = "[p2,z,p10] -> {A[i] -> B[i + p2]}".parse()?;
    let b: Relation = "[k,z] -> {B[i] -> C[i + k]}".parse()?;
    let joined = r.then(&b)?;
    let order = ["k", "p10", "p2", "z"].map(Name::from);
    assert_eq!(joined.parameters(), order);
    let empty = joined.difference(&joined)?.simplify()?;
    let restored: Relation = empty.to_string().parse()?;
    assert_eq!(restored.parameters(), order);
    assert!(restored.is_empty()?);
    assert!(restored.to_string().contains("A["));
    assert!(restored.to_string().contains("C["));
    assert_eq!(restored.reverse().domain()?.project(0)?.parameters(), order);
    assert!(b.align_params(&["z", "z"].map(Name::from)).is_err());
    assert_eq!(b.align_params(&order)?.parameters(), order);
    let context: Set = "[N] -> { : N=4 }".parse()?;
    let bounded: Set = "[N] -> { [i] : (i >= 0) and (i < N) }".parse()?;
    same(&bounded.assuming(&context)?, "[N] -> { [i] : N=4 and 0<=i<4 }")
}

#[test]
fn repeated_long_parameters_keep_names_scope_and_errors() -> Result<()> {
    let prefix = format!("p{}", "ab".repeat(128));
    let (lo, hi) = (format!("{prefix}1"), format!("{prefix}2"));
    let text = format!(
        "[{hi},unused,{lo}] -> {{A[i] -> B[j] :
            {lo} <= i < {hi} && true and {lo} <= j < {hi} & j = i+1}}"
    );
    let relation: Relation = text.parse()?;
    let restored: Relation = relation.to_string().parse()?;
    assert_eq!(restored.parameters(), [lo.as_str(), hi.as_str(), "unused"].map(Name::from));
    let params = at([(&lo, 1), (&hi, 3)]);
    assert_eq!(restored.pairs(&params, 4)?, [(Point::new("A", [1]), Point::new("B", [2]))]);
    let unknown = format!("{prefix}3");
    let invalid = text.replace("i+1", &unknown).parse::<Relation>().unwrap_err();
    assert!(invalid.to_string().ends_with(&format!("unknown variable {unknown}")));
    let duplicate = text.replace(&lo, &hi).parse::<Relation>().unwrap_err();
    assert!(duplicate.to_string().ends_with(&format!("duplicate parameter {hi}")));
    Ok(())
}

#[test]
fn conjoined_guards_keep_independent_local_witnesses() -> Result<()> {
    let set: Set = "{ A[i]: (exists (q: 0<=i-211q<=2)) and
        (exists (q: 211<=i-211q<=213)) and (i=1 or i=4 or i=212) }"
        .parse()?;
    same(&set, "{ A[1]; A[212] }")
}

#[test]
fn isl_operators_follow_the_integer_reader() -> Result<()> {
    for i in -5i32..=5 {
        let text = format!(
            "{{[i, -i%3, (-i)%3, 2i//3, (2*i)//3, i*-2, i*2//3, floor(i+i/2), ceil(i/2)] : i={i}}}"
        );
        let point = text.parse::<Set>()?.sample()?.unwrap().0;
        assert_eq!(
            point,
            Point::new(
                "",
                [
                    i,
                    -i.rem_euclid(3),
                    (-i).rem_euclid(3),
                    2 * i.div_euclid(3),
                    (2 * i).div_euclid(3),
                    i * (-2),
                    (i * 2).div_euclid(3),
                    i + i.div_euclid(2),
                    -(-i).div_euclid(2)
                ]
            )
        );
    }
    for (text, points) in [
        ("{ [i] : (i >= 0 and not (i > 2 or i=1)) or false }", "{ [0]; [2] }"),
        ("{ [i] : exists (a = [i/3] : i - 3a = 2) }", "{ [i] : i mod 3 = 2 }"),
    ] {
        same::<Space>(&text.parse()?, points)?;
    }
    let s: Set = "{ [x,y] : 0 <= x,y <= 5 and x,y << 2,3 }".parse()?;
    assert_eq!(s.count(&Values::new())?, 15.into());
    Ok(())
}

#[test]
fn nested_spaces_keep_tuple_structure() -> Result<()> {
    let left: Relation = "{ A[i] -> B[i+1] }".parse()?;
    let right: Relation = "{ A[i] -> C[i-1] }".parse()?;
    let product = left.range_product(&right)?;
    same(&product, "{ A[i] -> [B[i+1] -> C[i-1]] }")?;
    let nested = Wrapped::new(&product)?;
    let restored: Set = nested.set().to_string().parse()?;
    assert!(nested.unwrap(&restored)?.is_equal(&product)?);
    assert!(restored.unwrap()?.is_equal(&product)?);
    assert!(restored.project(0).is_err());
    assert!(left.reverse().domain_product(&right.reverse())?.is_equal(&product.reverse())?);
    Ok(())
}

#[test]
fn construct_a_pipeline_without_text() -> Result<()> {
    let b = Builder::new(["N"])?;
    let [i, n] = ["i", "N"].map(Expr::var);
    let stage = |name| b.set(tuple(name, [&i]), [i.ge(0), i.lt(&n)]);
    let data = b.relation(tuple("A", [&i]), tuple("B", [&i + 1]), [])?;
    let domain = stage("A")?.union(&stage("B")?);
    let problem =
        Problem::new(domain, [Rule::before("data", data.clone()), Rule::near("gap", data)])?;
    let parsed: Problem = "params = [N]
        domain = A[i] : 0<=i<N; B[i] : 0<=i<N
        data = A[i] -> B[i+1]
        gap = A[i] ~ B[i+1]"
        .parse()?;
    for kind in [Kind::Before, Kind::Near] {
        assert!(parsed.channel(kind).is_equal(&problem.channel(kind))?);
    }
    assert!(problem.domain().is_equal(parsed.domain())?);
    let memory =
        b.relation(tuple("A", [&i]), tuple("M", [&i % 3, (&i + 1).floor_div(4)]), [i.lt(&n)])?;
    same(&memory, "[N]->{ A[i]->M[i%3,floor((i+1)/4)] : i<N }")?;
    assert!(b.set(Tuple::scalar("A"), [i.lt(&n)]).is_err());
    assert!(b.set(tuple("A", [&i % 0]), []).is_err());
    Ok(())
}

#[test]
fn dimensions_and_one_sided_restrictions() -> Result<()> {
    let s: Set = "{ P[i,j]:0<=i,j<=3 }".parse()?;
    let row = s.fix(0, 2)?.permute(&[1, 0])?.rename("P".into(), "R".into())?;
    same(&row, "{R[i,2]:0<=i<=3}")?;
    assert!(s.permute(&[1, 1]).is_err());
    assert!(row.product(&row)?.restrict_domain(&"{R[1,2]}".parse()?)?.range()?.is_equal(&row)?);
    let order = row.lex_less_than(&row)?;
    same(&order.deltas()?, "{R[i,0]:1<=i<=3}")?;
    same(&order.restrict_range(&"{R[1,2]}".parse()?)?.domain()?, "{R[0,2]}")?;
    assert!(row.identity()?.then(&order)?.is_equal(&order)?);
    Ok(())
}

#[test]
fn closed_ranges_and_guarded_coordinates() -> Result<()> {
    let set: Set = "[N=2]->{A[i=0:N,j=-1:1]:i/2<=j}".parse()?;
    same(&set, "[N]->{A[i,j]:N=2 and 0<=i<=2 and -1<=j<=1 and i<=2j}")?;
    let graph: Relation = "{A[i,j] -> B[i+j/2 : j>0; i : j<=0]}".parse()?;
    same(&graph, "{A[i,j]->B[k]: j>0 and 2k=2i+j; A[i,j]->B[i]: j<=0}")?;
    assert!("{[i]->[i : i>0; i+1 : i>3]}".parse::<Relation>().is_err());
    let choice: Relation = "{[i] -> [i>0 ? i : -i]}".parse()?;
    same(&choice, "{[i]->[max(i,-i)]}")
}

#[test]
fn repeated_extrema_share_branches_across_a_tuple_and_its_guards() -> Result<()> {
    let i = Expr::var("i");
    let capped = i.max(-2).min(3);
    let reversed = Expr::constant(3).min(Expr::constant(-2).max(&i));
    let guards = (0..20).map(|k| (&capped + k).equal(&reversed + k));
    let map = Request::new(Some(512), None)
        .run(|| tuple("A", [&i]).to(tuple("B", [&capped, &reversed]), guards))?;
    same(&map, "{ A[i] -> B[-2,-2]: i<-2; A[i] -> B[i,i]: -2<=i<=3; A[i] -> B[3,3]: i>3 }")
}

#[test]
fn repeated_extrema_keep_existential_scopes_separate() -> Result<()> {
    let set: Set = "{ A[i] : (exists q : q = -2 and i = min(q,3))
        or (exists q : q = 5 and i = min(q,3)) }"
        .parse()?;
    same(&set, "{ A[-2]; A[3] }")
}

#[test]
fn builder_projects_witnesses_under_boolean_masks() -> Result<()> {
    let [i, k] = ["i", "k"].map(Expr::var);
    let b = Builder::default();
    let evens = b.exists(["k"])?.set(tuple("A", [&i]), [i.equal(&k * 2), !(i.lt(0) | i.gt(8))])?;
    same(&evens, "{A[i] : 0<=i<=8 and i%2=0}")?;
    assert!(b.set(tuple("A", [&i]), [i.equal(&k)]).is_err());
    let clamped = b.relation(tuple("A", [&i]), tuple("M", [i.min(5).max(2)]), [])?;
    same(&clamped, "{A[i]->M[2]:i<2; A[i]->M[i]:2<=i<=5; A[i]->M[5]:i>5}")?;
    let pieces = (0..32).map(|v| b.set(tuple("A", [v]), [])).collect::<Result<Vec<_>>>()?;
    assert_eq!(Set::union_all(&pieces).points(&Values::new(), 32)?.len(), 32);
    Ok(())
}

#[test]
fn undefined_coordinates_exclude_their_domain_only_in_the_current_tuple() -> Result<()> {
    for token in ["NaN", "NAN", "nan"] {
        let r: Relation = format!("{{ [i] -> [{token}] }}").parse()?;
        assert!(r.is_empty()?);
    }
    let r: Relation = "{ Sym=[N] A[i]->[NaN : i=0; i : i>=0] : i<N;
        B[0]->[1,NaN,5]; C[0]->[N] }"
        .parse()?;
    same(&r, "[N]->{ A[i]->[i] : 0<i<N; C[0]->[N] }")?;
    assert!("{ [NaN] }".parse::<Set>()?.is_empty()?);
    assert!("{ Sym=[N,N] [N] }".parse::<Set>().is_err());
    assert!("{ [i] -> [NaN : i >] }".parse::<Relation>().is_err());
    Ok(())
}

#[test]
fn bulk_algebra_retains_tuple_order_and_reports_the_first_failure() -> Result<()> {
    let spaces = (0..256)
        .rev()
        .map(|i| {
            let param = if i == 0 { "Z" } else { "A" };
            format!("S{i:03}[x] : {param} <= x <= {param} + 2")
        })
        .collect::<Vec<_>>()
        .join("; ");
    let set: Set = format!("[A,Z] -> {{ {spaces} }}").parse()?;
    assert_eq!(set.lex_min(&Values::new()), Err(Error::Missing("Z".into())));
    let first = set.simplify()?.lex_min(&at([("Z", 4), ("A", 5)]))?;
    assert_eq!(first.len(), 256);
    assert_eq!(first[0], Point::new("S000", [4]));
    assert_eq!(first[255], Point::new("S255", [5]));
    let subset = set.fix(0, 4)?;
    let identity = set.identity()?;
    let restricted = identity.restrict_range(&subset)?;
    assert!(restricted.is_equal(&identity.restrict(&set, &subset)?)?);
    assert!(restricted.is_equal(&subset.identity()?)?);
    assert!(set.intersection(&subset)?.difference(&subset)?.is_empty()?);
    Ok(())
}

mod image {
    use super::stops;
    use icosa::{Relation, Request, Result};

    fn check(edge: &str, left: &str, right: &str, test: &str, expected: bool) -> Result<()> {
        let edge: Relation = edge.parse()?;
        let (left, right, test): (Relation, Relation, Relation) =
            (left.parse()?, right.parse()?, test.parse()?);
        let image = left.reverse().then(&edge)?.then(&right)?;
        assert_eq!(!image.intersection(&test)?.is_empty()?, expected);
        assert_eq!(edge.image_intersects(&left, &right, &test)?, expected);
        Ok(())
    }

    #[test]
    fn difference_chains_cross_the_small_graph_limits() -> Result<()> {
        // The path has n-1 edges of weight 3. Closing it with an upper
        // bound one below the path length creates a positive cycle.
        for n in [2, 8, 14, 15, 16, 32, 33, 40] {
            let vars = (0..n).map(|i| format!("x{i}")).collect::<Vec<_>>();
            let steps = vars.windows(2).map(|w| format!("{}+3 <= {}", w[0], w[1]));
            let args = vars.join(",");
            let edge = format!(
                "{{ A[{args}] -> B[{}] : {} }}",
                vars[n - 1],
                steps.collect::<Vec<_>>().join(" and ")
            );
            let source = format!("{{ A[{args}] -> [x0] }}");
            for (limit, expected) in [(3 * n - 4, false), (3 * n - 3, true)] {
                let test = format!("{{ [i] -> [j] : j <= i+{limit} }}");
                check(&edge, &source, "{ B[j] -> [j] }", &test, expected)?;
            }
        }
        Ok(())
    }

    #[test]
    fn difference_paths_widen_and_reject_only_proven_contradictions() -> Result<()> {
        let source = "{ A[x,y] -> [x] }";
        let target = "{ B[z] -> [z] }";
        for step in ["9223372036854775807", "9223372036854775808", "18446744073709551623"] {
            let edge = format!("{{ A[x,y] -> B[z] : y=x+{step} and z=y+{step} }}");
            check(&edge, source, target, "{ [i] -> [j] : j <= i }", false)?;
            check(&edge, source, target, "{ [i] -> [j] : j > i }", true)?;
        }
        Ok(())
    }

    #[test]
    fn strict_order_and_prefix_ties_are_different_questions() -> Result<()> {
        let source = "{A[i]->[i,4*i+2,0]}";
        let target = "{B[j]->[j,4*j+2,1]}";
        let bad = "{[a,b,c]->[x,y,z]: a>x or (a=x and b>y) or (a=x and b=y and c>=z)}";
        let prefix = "{[a,b,c]->[a,b,z]}";
        for (edge, reversed, tied) in [
            ("{A[i]->B[i]}", false, true),
            ("{A[i]->B[i+1]}", false, false),
            ("{A[i]->B[i-1]}", true, false),
            ("{A[i]->B[i]: i<0; A[i]->B[i-1]: i>=0}", true, true),
        ] {
            check(edge, source, target, bad, reversed)?;
            check(edge, source, target, prefix, tied)?;
        }
        check("{A[0]->B[0]}", "{A[i]->[]}", "{B[i]->[]}", "{[]->[]}", true)
    }

    #[test]
    fn match_spaces_and_keep_guards_on_both_endpoints() -> Result<()> {
        let edge = "[N]->{A[i]->B[i]: i=N; C[]->D[]}";
        let source = "[N]->{A[i]->S[i+1]: i>=1; A[i,j]->S[0]; C[]->P[5]}";
        let target = "[N]->{B[j]->T[j+2]: j<=2; D[]->Q[6]}";
        check(edge, source, target, "{S[1]->T[2]; S[4]->T[5]; P[5]->T[6]}", false)?;
        check(edge, source, target, "[N]->{S[2]->T[3]: N=2}", false)?;
        check(edge, source, target, "[N]->{S[2]->T[3]: N=1}", true)?;
        check(edge, source, target, "{S[0]->T[0]; P[5]->Q[6]}", true)?;
        check(edge, source, "{X[j]->T[j]}", "{S[i]->T[j]}", false)
    }

    #[test]
    fn keep_independent_witnesses_and_all_multivalued_choices() -> Result<()> {
        let edge = "{A[i]->B[i+1]: -4<=i<=3}";
        let left = "{A[i]->[i]; A[i]->[-i]}";
        let right = "{B[j]->[k]: j<=k<=j+1}";
        check(edge, left, right, "{[2]->[-1]}", true)?;
        check(edge, left, right, "{[2]->[2]}", false)?;
        let left = "{A[i]->[floor(i/3),i%3]}";
        let right = "{B[j]->[floor(j/3),j%3]}";
        check(edge, left, right, "{[a,2]->[a+1,0]}", true)?;
        check(edge, left, right, "{[a,2]->[a,0]}", false)?;
        check(edge, "{A[i]->[u]:2*u=i}", "{B[j]->[u]:2*u=j}", "{[a]->[b]}", false)
    }

    #[test]
    fn feasibility_limits_are_not_negative_answers() -> Result<()> {
        let identity: Relation = "{[i]->[i]}".parse()?;
        stops(0, || identity.image_intersects(&identity, &identity, &identity));
        Ok(())
    }

    #[test]
    fn mixed_constraints_require_an_exact_image_witness() -> Result<()> {
        let edge = "[N]->{A[i,k]->B[j]: i<N and N<=j and 2k=3i}";
        let left = "{A[i,k]->[i]}";
        let right = "{B[j]->[j]}";
        let reversed = "{[a]->[b]: a>=b}";
        check(edge, left, right, reversed, false)?;
        check(edge, left, right, "{[1]->[b]}", false)?;
        check(edge, left, right, "{[1]->[b]; [2]->[b]}", true)?;

        let edge: Relation = edge.parse()?;
        let (left, right, reversed) = (left.parse()?, right.parse()?, reversed.parse()?);
        let request = Request::new(Some(1), None);
        assert!(!request.run(|| edge.image_intersects(&left, &right, &reversed))?);
        Ok(())
    }

    #[test]
    fn free_outputs_and_repeated_definitions_keep_their_constraints() -> Result<()> {
        let edge = "{A[i]->B[i]}";
        check(edge, "{A[i]->[s]}", "{B[i]->[t]}", "{[s]->[t]:s<t}", true)?;
        check(edge, "{A[i]->[s]: s=i and s=2*i}", "{B[j]->[j]}", "{[s]->[t]:t!=0}", false)?;
        check(edge, "{A[i]->[i,i+1]}", "{B[i]->[i]}", "{[a,b]->[c]:a=c and a<b}", true)
    }

    #[test]
    fn the_image_joins_output_spaces_but_keeps_their_individual_guards() -> Result<()> {
        let edge = "[N]->{A[i]->B[i+N]:0<=i<4}";
        let left = "{A[i]->X[k]:i=2*k; A[i]->Y[k]:i=2*k+1}";
        let right = "[N]->{B[j]->Z[j-N]:N<=j<N+4}";
        check(edge, left, right, "{X[a]->Z[b]:b!=2*a; Y[a]->Z[b]:b!=2*a+1}", false)?;
        check(edge, left, right, "{X[1]->Z[2]}", true)?;
        check(edge, left, "[N]->{B[j]->Z[j-N]:N<=j<N+3}", "{Y[1]->Z[b]}", false)?;
        check("{A[i]->B[j]:i<j and j<=i}", "{A[i]->[i]}", "{B[j]->[j]}", "{[a]->[b]}", false)
    }

    #[test]
    fn coverage_by_one_space_does_not_relax_another_spaces_guard() -> Result<()> {
        let edge = "{A[i]->B[j]:0<=i<=7 and 0<=j<=7 and i=j}";
        let left = "{A[i]->S[i,0]:i>=-1; A[i]->T[i,4]:i<=2}";
        let right = "{B[j]->U[j,1]:j<=9}";
        let missed = "{T[x,p]->U[y,q]:x>=3; S[x,p]->U[y,q]:p=q}";
        let hit = "{T[x,p]->U[y,q]:x>=2; S[x,p]->U[y,q]:p=q}";
        check(edge, left, right, missed, false)?;
        check(edge, left, right, hit, true)?;
        check(edge, left, "{B[j]->U[j,1]:j<=1}", hit, false)
    }

    #[test]
    fn constant_outputs_keep_signed_and_modular_tests_exact() -> Result<()> {
        let edge = "{A[i]->B[i+1]:0<=i<=4}";
        let left = "{A[i]->[i,-5]}";
        let right = "{B[j]->[j,2]}";
        let test = "{[i,p]->[j,q]:p>q or (p-2*q)%3!=0 or (p+q=-3 and j=i)}";
        check(edge, left, right, test, false)?;
        check(edge, left, "{B[j]->[j,3]}", test, true)?;
        check(edge, left, "{B[j]->[j-1,2]}", test, true)
    }
}

#[test]
fn single_guard_coverage_checks_every_piece_and_condition() -> Result<()> {
    let points: Set = "{ S[2,4]; S[4,6] }".parse()?;
    for (condition, expected) in [
        ("i != 3", true),
        ("i != 4", false),
        ("j % 2 = 0", true),
        ("j % 4 = 0", false),
        ("j = i + 2", true),
        ("j = 4", false),
    ] {
        let guard = format!("{{ S[i,j] : i > 0 and j <= 6 and {condition} }}").parse()?;
        assert_eq!(points.is_subset(&guard)?, expected, "{condition}");
    }
    Ok(())
}

#[test]
fn compound_order_covers_every_pair_only_with_all_ties() -> Result<()> {
    let pairs: Relation = "{ A[i,j]->A[k,l]: 0<=i,j,k,l<8 and (i-k)%3=0 }".parse()?;
    let order: Relation = "{ A[i,j]->A[k,l]: 3i+4j < 3k+4l;
        A[i,j]->A[k,l]: 3i+4j = 3k+4l and i<k }"
        .parse()?;
    let both = order.union(&order.reverse());
    let diagonal: Relation = "{ A[i,j]->A[i,j] }".parse()?;
    assert!(!pairs.is_subset(&both)?);
    let query = Request::default();
    let complete = both.union(&diagonal);
    assert!(query.run(|| pairs.is_subset(&complete))?);
    assert_eq!(query.count(Work::Sample), 0);
    let missing: Relation = "{ A[i,j]->A[i,j]: i!=3 }".parse()?;
    assert!(!pairs.is_subset(&both.union(&missing))?);
    let partial: Relation = "{ A[i,j]->A[k,l]: 3i+4j != 3k+4l; A[i,j]->A[i,j] }".parse()?;
    let all: Relation = "{ A[i,j]->A[k,l]: 0<=i,j,k,l<8 }".parse()?;
    assert!(!all.is_subset(&partial)?);
    Ok(())
}

#[test]
fn sampling_skips_a_wide_residue_axis_and_recovers_the_original_pair() -> Result<()> {
    // Solving the three equations leaves one axis with 144 residue
    // branches, but the narrow band on i and j offers a cheaper pivot.
    let map: Relation = "{ A[i,j,k] -> B[l,p,q] :
        3q-4k=-6 and 3k-4p=4 and k-l=-2 and 0<=3j-4i<=1
        and 3k-4j>=4 and p-q>=-7 and p!=k and k-j!=-7 and j-k!=4 and i-l!=-6 }"
        .parse()?;
    let (left, right, _) = Request::new(Some(64), None).run(|| map.sample())?.unwrap();
    let pair: Relation = format!("{{ {left} -> {right} }}").parse()?;
    assert!(pair.is_subset(&map)?);
    stops(1, || map.sample());
    Ok(())
}

#[test]
fn projection_drops_only_independent_integer_definitions() -> Result<()> {
    let map: Relation = "[N] -> {
        A[i] -> B[i+N,-i,j] : i>=N;
        C[i] -> D[j] : 2j=i;
        E[i] -> F[j] : j=i and j=N;
        G[i] -> H[j,k] : j+k=i and k>=3 and j>=1;
        I[i] -> J[j] : j=i+1 and j<0
    }"
    .parse()?;
    let expected = "[N] -> { A[i] : i>=N; C[i] : i%2=0; E[N]; G[i] : i>=4; I[i] : i<=-2 }";
    same(&map.domain()?, expected)?;
    same(&map.reverse().range()?, expected)
}

#[test]
fn projecting_before_renaming_keeps_the_printed_residue_order() -> Result<()> {
    let map: Relation = "[N] -> { A[x,y] -> B[floor((x+N)/7),y+7] :
        x % 3 != 1 and -5 <= x <= 8 and -4 <= y <= 7 }"
        .parse()?;
    assert_eq!(map.range()?.to_string(), map.reverse().domain()?.to_string());
    Ok(())
}

#[test]
fn range_and_slot_renaming_preserve_wrapping_guards_and_large_coefficients() -> Result<()> {
    let map: Relation = "[N] -> { S[i] -> [T[j] -> U[k]] : j=3*i and k=floor(i/7) and i<N;
        R[i] -> [T[0] -> U[i]] : i >= N; S[i] -> V[x] : false;
        A[i] -> A[j] : 18446744073709551619*i - 18446744073709551618*j=N }"
        .parse()?;
    let reverse = map.reverse();
    assert!(reverse.reverse().is_equal(&map)?);
    let range = map.range()?;
    assert!(range.is_equal(&reverse.domain()?)?);
    assert!(range.spaces().any(|s| s == &Space::tuple("V", 1).unwrap()));
    assert!(map.has_fixed_point()?);
    let shifted: Relation = "{ A[i] -> A[j] : i - j = 1 }".parse()?;
    assert!(!shifted.has_fixed_point()?);
    Ok(())
}

#[test]
fn equal_coordinates_in_one_difference_solve() -> Result<()> {
    let r: Relation = "{ [i,j,k] -> [u,v] : 0 <= i < 64 and j >= 0
                         and u=j and i <= v <= i+1 }"
        .parse()?;
    let request = Request::new(Some(1), None);
    let pairs = [(1, 0), (0, 1), (2, 1), (1, 0)];
    assert_eq!(request.run(|| r.equal_coordinates(&pairs))?, [true, false, false, true]);
    assert!(request.count(Work::Sample) <= 1);
    // A chain of tight inequalities fixes a difference, even across a parameter.
    let r: Relation = "[N] -> { A[i,j] -> B[u,v] : i <= N <= u <= i and
                          j+3 <= v and v <= j+3 }"
        .parse()?;
    assert_eq!(r.equal_coordinates(&[(0, 0), (1, 1), (1, 0)])?, [true, false, false]);
    // Equal values in one sample are insufficient. Either end is free to move.
    let r: Relation = "{ A[i] -> B[j] : 0 <= i <= j <= 3 }".parse()?;
    assert_eq!(r.equal_coordinates(&[(0, 0)])?, [false]);
    Ok(())
}

#[test]
fn coordinate_mask_covers_every_piece_and_parameter() -> Result<()> {
    let r: Relation = "[N] -> { A[i,j] -> B[j,i] : N=0;
                           [C[i] -> D[j]] -> [E[j] -> F[i+N]] : N>=1;
                           G[i,j] -> H[u,v] : i<j and j<=v and v<=i }"
        .parse()?;
    assert_eq!(r.equal_coordinates(&[(0, 1), (1, 0)])?, [false, true]);
    let same: Relation = "{ [A[i] -> B[j]] -> C[j,i] }".parse()?;
    assert_eq!(same.equal_coordinates(&[(1, 0), (0, 1)])?, [true, true]);
    assert!(!same.has_fixed_point()?);
    let r: Relation = "[N] -> { A[i] -> B[i] : N>=0; A[i] -> B[i+1] : N<0 }".parse()?;
    assert_eq!(r.equal_coordinates(&[(0, 0)])?, [false]);
    Ok(())
}

#[test]
fn coordinate_mask_proves_integer_consequences() -> Result<()> {
    let wide = "10000000000000000000000000000000000000000000";
    for (text, expected) in [
        ("{ A[i] -> B[j] : i<=j<=i+1 and (j-i)%2=0 }", true),
        ("{ A[i] -> B[j] : i<=j<=i+2 and (j-i)%2=0 }", false),
        ("{ A[i] -> B[floor(i/2)] : -1<=i<=0 }", true),
        ("{ A[i] -> B[floor(i/2)] : -2<=i<=0 }", false),
        ("{ A[i] -> B[j] : 2i=j and j=0 }", true),
        ("{ A[i] -> B[j] : i!=j and i<=j and j<=i }", true),
        ("{ A[i] -> B[j] : exists k : k>=0 and 2k+1=2i and j>i }", true),
        ("{ A[i] -> B[j] : i!=j }", false),
        (&format!("{{ A[{wide}] -> B[{wide}] }}"), true),
        (&format!("{{ A[{wide}] -> B[{wide}+1] }}"), false),
    ] {
        let r: Relation = text.parse()?;
        assert_eq!(r.equal_coordinates(&[(0, 0)])?, [expected], "{text}");
    }
    Ok(())
}

#[test]
fn one_integer_witness_can_refute_several_equalities() -> Result<()> {
    let r: Relation = "{ A[i,j] -> B[u,v] : i=j and u=v and u=2i and i>=1 }".parse()?;
    let request = Request::default();
    let pairs = [(0, 0), (1, 1), (0, 1)];
    assert_eq!(request.run(|| r.equal_coordinates(&pairs))?, [false; 3]);
    assert!(request.count(Work::Sample) <= 3, "at most one search for each pair");
    Ok(())
}

#[test]
fn coordinate_mask_checks_empty_spaces_and_request_limits() -> Result<()> {
    let pairs = [(1, 0), (0, 1)];
    assert_eq!(Relation::default().equal_coordinates(&pairs)?, [true, true]);
    let empty: Relation = "{ A[i,j] -> B[u,v] : false }".parse()?;
    assert_eq!(empty.equal_coordinates(&pairs)?, [true, true]);
    let invalid: Relation = "{ A[i,j] -> B[u,v]; Z[i] -> T[j] : false }".parse()?;
    assert!(matches!(invalid.equal_coordinates(&pairs), Err(Error::Invalid(_))));
    assert_eq!(invalid.equal_coordinates(&[])?, Vec::<bool>::new());
    let r: Relation = "{ A[i] -> B[j] : i<=j<=i+1 and (j-i)%2=0 }".parse()?;
    for limit in [0, 1] {
        stops(limit, || r.equal_coordinates(&[(0, 0)]));
    }
    let cancelled = Request::default();
    cancelled.cancel();
    assert_eq!(cancelled.run(|| r.equal_coordinates(&[(0, 0)])), Err(Error::Cancelled));
    Ok(())
}

#[test]
fn explicit_parameters_and_piece_local_coordinates() -> Result<()> {
    let i = Expr::var("i");
    let n = Expr::param("N");
    let domain = set([tuple("A", [&i]), tuple("C", [&i])], [i.ge(0), i.lt(&n)])?;
    same(&domain, "[N]->{ A[i]:0<=i<N; C[i]:0<=i<N }")?;
    let edges = tuple("A", [&i]).to(tuple("C", [&n - &i - 1]), [i.ge(0), i.lt(&n)])?;
    same(&edges, "[N]->{ A[i]->C[N-i-1]:0<=i<N }")?;
    let problem = Problem::from_dependencies(domain.clone(), edges.clone())?;
    let times = problem.solve(&Solver::default())?.map()?;
    assert!(times.domain()?.is_equal(&domain)?);
    assert!(edges.is_subset(&times.lex_less_than(&times)?)?);

    let scalar = Tuple::scalar("S").to(tuple("C", [&n]), [n.gt(0)])?;
    same(&scalar, "[N]->{ S[]->C[N]:N>0 }")?;
    let local = Expr::var("N");
    let all = set([tuple("A", [&local]), tuple("C", [&n])], [])?;
    same(&all, "[N]->{ A[i]; C[N] }")
}

#[test]
fn expressions_read_from_text() -> Result<()> {
    let [i, j] = ["i", "j"].map(Expr::var);
    let n = Expr::param("N");
    let [first, second] = ["i", "j"].map(|name| Affine::parameter(name.into()));
    for (slot, text) in [
        (&i * 3 - &j + 7, r#"{"sum":[["3",I],["-1",J],["1",{"linear":["7",[]]}]]}"#),
        (
            (i.clone().floor_div(3) * 2 + &n).floor_div(5) % 4,
            r#"{"modulo":[{"floor":[{"sum":[["2",{"floor":[I,"3"]}],["1",N]]},"5"]},"4"]}"#,
        ),
        (
            (&i + i.clone().floor_div(4) - &j) % 7,
            r#"{"modulo":[{"sum":[["1",I],["1",{"floor":[I,"4"]}],["-1",J]]},"7"]}"#,
        ),
        (i.min(&n).max(&j * -1), r#"{"maximum":[{"minimum":[I,N]},{"sum":[["-1",J]]}]}"#),
        (
            Expr::constant(Int::from(1) << 80usize) - &n * 2,
            r#"{"sum":[["1",{"linear":["1208925819614629174706176",[]]}],["-2",N]]}"#,
        ),
        (Expr::from(second * Int::from(-2) + first), r#"{"linear":["0",[["i","1"],["j","-2"]]]}"#),
    ] {
        let text = text
            .replace('I', r#"{"linear":["0",[["i","1"]]]}"#)
            .replace('J', r#"{"linear":["0",[["j","1"]]]}"#)
            .replace('N', r#"{"parameter":"N"}"#);
        let read: Expr = serde_json::from_str(&text).expect(&text);
        assert_eq!(read.to_string(), slot.to_string());
        for [a, b, c] in grid([-7..=7, -3..=3, -2..=2], |_| true) {
            let values = at([("i", a), ("j", b), ("N", c)]);
            assert_eq!(read.evaluate(&values)?, slot.evaluate(&values)?, "{slot} at {values:?}");
        }
        let graph = |x: &Expr| tuple("A", [&i, &j]).to(tuple("Slot", [x]), []);
        assert!(graph(&read)?.is_equal(&graph(&slot)?)?, "{slot}");
    }
    Ok(())
}

#[test]
fn expression_text_is_checked() {
    let read = |text: &str| serde_json::from_str::<Expr>(text);
    for good in [
        r#"{"floor":[{"parameter":"N"},"3"]}"#,
        r#"{"modulo":[{"parameter":"N"},"3"]}"#,
        r#"{"linear":["-4",[["i","1"],["j","-2"]]]}"#,
    ] {
        assert!(read(good).is_ok(), "{good}");
    }
    for bad in [
        r#"{"floor":[{"parameter":"N"},"0"]}"#,
        r#"{"floor":[{"parameter":"N"},"-3"]}"#,
        r#"{"modulo":[{"parameter":"N"},"0"]}"#,
        r#"{"modulo":[{"parameter":"N"},"-3"]}"#,
        r#"{"linear":["-4",[["i","1"],["i","-2"]]]}"#,
        r#"{"linear":["-4",[["j","1"],["i","-2"]]]}"#,
        r#"{"linear":["-4",[["i","0"]]]}"#,
        r#"{"linear":["-4",[["","1"]]]}"#,
        r#"{"linear":["four",[]]}"#,
        r#"{"quotient":[{"parameter":"N"},"3"]}"#,
    ] {
        assert!(read(bad).is_err(), "{bad}");
    }
}

#[test]
fn guards_reject_undeclared_names_and_parameter_capture() -> Result<()> {
    let [i, k] = ["i", "k"].map(Expr::var);
    let n = Expr::param("N");
    let local = Expr::var("N");
    assert!(set([tuple("A", [&i]), tuple("B", [&k])], [i.lt(&n)]).is_err());
    assert!(tuple("A", [&i]).to(tuple("B", [&i]), [i.lt(&k)]).is_err());
    assert!(tuple("A", [&n]).to(tuple("B", [&local]), []).is_err());
    assert!(tuple("A", [&local]).to(tuple("B", [&n]), []).is_err());
    assert!(tuple("A", [&i]).to(tuple("B", [&i]), [i.lt(&n), i.lt(&local)]).is_err());
    let b = Builder::new(["N", "unused"])?.exists(["k"])?;
    let evens = b.set(tuple("A", [&i]), [i.equal(&k * 2), i.lt(&n)])?;
    same(&evens, "[N]->{A[i]:i%2=0 and i<N}")?;
    assert_eq!(evens.parameters(), ["N", "unused"].map(Name::text));
    assert!(b.set(tuple("A", [&i]), [i.lt(Expr::param("k"))]).is_err());
    Ok(())
}

#[test]
fn image_and_preimage_preserve_masks_and_parameter_spaces() -> Result<()> {
    let map: Relation = "[N] -> { A[i]->B[i%3]:0<=i<N; A[i]->C[i+1]:0<=i<N; X[]->B[0] }".parse()?;
    let source: Set = "[M] -> { A[i]:0<=i<M }".parse()?;
    let target: Set = "{ B[1]; C[3] }".parse()?;
    let image = map.image(&source)?;
    assert_eq!(image.parameters(), ["M", "N"].map(Name::text));
    assert!(image.is_equal(&map.restrict_domain(&source)?.range()?)?);
    same(&map.preimage(&target)?, "[N]->{ A[i]:0<=i<N and (i%3=1 or i=2) }")?;
    assert!(map.preimage(&target)?.is_equal(&map.reverse().image(&target)?)?);
    let empty = map.image(&"[M]->{Y[M]}".parse()?)?;
    assert!(empty.is_empty()?);
    assert_eq!(empty.parameters(), image.parameters());
    Ok(())
}
