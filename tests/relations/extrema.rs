mod segmented;

use super::{at, grid, poly, same, stops};
use icosa::{
    Error, Int, Name, Point, Relation, Request, Result, Set, Values,
    algebra::{AxisBounds, ParametricVertex, Piecewise},
    runtime::Limit,
};

/// Check both extrema of a map from S to T at one input against its enumerated targets.
fn check_extrema<const N: usize, const M: usize>(
    [first, last]: &[Piecewise; 2],
    params: &Values,
    input: [i64; N],
    targets: &[[i64; M]],
) -> Result<()> {
    let input = Point::new("S", input);
    let point = |target: Option<&[i64; M]>| target.map(|&t| Point::new("T", t));
    assert_eq!(first.evaluate(&input, params)?, point(targets.iter().min()), "{input}");
    assert_eq!(last.evaluate(&input, params)?, point(targets.iter().max()), "{input}");
    Ok(())
}

#[test]
fn nested_signed_floors_are_single_valued() -> Result<()> {
    let map: Relation = "{ [a,b] -> [floor((b - 2*floor((-a)/4))/5)] }".parse()?;
    for f in [map.lex_min()?, map.lex_max()?] {
        assert!(f.graph().is_equal(&map)?);
        for a in -8i32..=8 {
            let b = 2 * a - 3;
            let y = (b - 2 * (-a).div_euclid(4)).div_euclid(5);
            assert_eq!(
                f.evaluate(&Point::new("", [a, b]), &Values::new())?,
                Some(Point::new("", [y]))
            );
        }
    }
    Ok(())
}

#[test]
fn narrow_floor_guard_has_a_partial_minimum() -> Result<()> {
    let map: Relation =
        "{ A[i] -> B[j] : exists (z : 1000003*z <= i <= 1000003*z+4 and j >= z) }".parse()?;
    let f = map.lex_min()?;
    same(f.graph(), "{ A[i] -> B[j] : 1000003*j <= i <= 1000003*j+4 }")?;
    assert!(matches!(map.lex_max(), Err(Error::Unbounded)));
    for i in [-1_000_004i32, -1_000_002, -1, 0, 4, 5, 1_000_003] {
        let y = (i.rem_euclid(1_000_003) <= 4).then(|| Point::new("B", [i.div_euclid(1_000_003)]));
        assert_eq!(f.evaluate(&Point::new("A", [i]), &Values::new())?, y);
    }
    Ok(())
}

#[test]
fn a_union_has_an_optimum_although_one_of_its_clauses_has_none() -> Result<()> {
    let map: Relation = "{ A[i] -> B[0,j] : 2*j >= i; A[i] -> B[1,j] : 2*j <= i }".parse()?;
    same(map.lex_min()?.graph(), "{ A[i] -> B[0,j] : i <= 2*j <= i+1 }")?;
    same(map.lex_max()?.graph(), "{ A[i] -> B[1,j] : i-1 <= 2*j <= i }")?;
    let open: Relation = "{ A[i] -> B[1,j] : 2*j >= i; A[i] -> B[0,j] : 2*j <= i }".parse()?;
    assert!(matches!(open.lex_min(), Err(Error::Unbounded)));
    assert!(matches!(open.lex_max(), Err(Error::Unbounded)));
    Ok(())
}

#[test]
fn an_axis_without_a_bound_has_an_optimum_on_its_other_side_only() -> Result<()> {
    for guard in ["", " and i % 2 = 0", " and i >= 3"] {
        let below: Relation = format!("{{ A[i] -> B[j] : j <= i{guard} }}").parse()?;
        let above: Relation = format!("{{ A[i] -> B[j] : j >= i{guard} }}").parse()?;
        let ends = format!("{{ A[i] -> B[j] : j = i{guard} }}");
        assert!(matches!(below.lex_min(), Err(Error::Unbounded)));
        assert!(matches!(above.lex_max(), Err(Error::Unbounded)));
        assert!(below.first()?.is_empty()?);
        assert!(above.last()?.is_empty()?);
        for end in [below.lex_max()?.graph(), &below.last()?, above.lex_min()?.graph()] {
            same(end, &ends)?;
        }
    }
    Ok(())
}

#[test]
fn an_unbounded_second_axis_leaves_the_maximum() -> Result<()> {
    let second: Relation = "{ A[i] -> B[x,y] : i <= x <= i + 2 and y <= x }".parse()?;
    assert!(matches!(second.lex_min(), Err(Error::Unbounded)));
    assert!(second.first()?.is_empty()?);
    same(second.lex_max()?.graph(), "{ A[i] -> B[i+2,i+2] }")
}

#[test]
fn a_clause_without_an_optimum_competes_with_its_attained_prefix() -> Result<()> {
    let loses: Relation = "{ S[] -> A[1,j]; S[] -> A[0,j] : j >= 4 and j % 3 = 0 }".parse()?;
    same(loses.lex_min()?.graph(), "{ S[] -> A[0,6] }")?;
    assert!(matches!(loses.lex_max(), Err(Error::Unbounded)));
    let wins: Relation = "{ S[] -> A[0,j]; S[] -> A[1,0] }".parse()?;
    assert!(matches!(wins.lex_min(), Err(Error::Unbounded)));
    same(wins.lex_max()?.graph(), "{ S[] -> A[1,0] }")?;

    let by_parameter: Relation =
        "[N] -> { A[] -> B[0,j] : j >= N and N >= 0; A[] -> B[1,j] : j <= 0 }".parse()?;
    assert!(matches!(by_parameter.lex_min(), Err(Error::Unbounded)));
    same(&by_parameter.first()?, "[N] -> { A[] -> B[0,N] : N >= 0 }")?;
    same(by_parameter.lex_max()?.graph(), "[N] -> { A[] -> B[1,0] }")?;
    let guarded: Relation =
        "[N] -> { A[] -> B[0,j] : j >= N and N >= 0; A[] -> B[1,j] : j <= 0 and N >= 0 }"
            .parse()?;
    same(guarded.lex_min()?.graph(), "[N] -> { A[] -> B[0,N] : N >= 0 }")
}

#[test]
fn clauses_can_stop_at_different_axes() -> Result<()> {
    let text = "A[i] -> B[0,0,k] : k <= i; A[i] -> B[0,j,0] : j <= i";
    let above: Relation = format!("{{ {text}; A[i] -> B[1,0,0] }}").parse()?;
    assert!(matches!(above.lex_min(), Err(Error::Unbounded)));
    assert!(above.first()?.is_empty()?);
    same(above.lex_max()?.graph(), "{ A[i] -> B[1,0,0] }")?;
    let below: Relation = format!("{{ {text}; A[i] -> B[-1,0,0] }}").parse()?;
    same(below.lex_min()?.graph(), "{ A[i] -> B[-1,0,0] }")?;
    same(below.lex_max()?.graph(), "{ A[i] -> B[0,i,0] : i > 0; A[i] -> B[0,0,i] : i <= 0 }")
}

const DIVISORS: [i64; 9] = [3, 5, 7, 11, 13, 17, 19, 23, 29];

/// Nine coupled quotients. Their exact domain needs one floor for each.
fn quotients() -> String {
    let names: Vec<_> = (0..DIVISORS.len()).map(|k| format!("q{k}")).collect();
    let bounds = DIVISORS.iter().zip(&names).map(|(d, q)| format!("{d}*{q} >= i"));
    let bounds = bounds.collect::<Vec<_>>().join(" and ");
    format!("exists ({} : {bounds} and {} <= 1000)", names.join(","), names.join("+"))
}

/// Whether the quotients at `i` exist: their least values are the ceilings of `i / d`.
fn occupied(i: i64) -> bool {
    DIVISORS.iter().map(|d| -(-i).div_euclid(*d)).sum::<i64>() <= 1000
}

#[test]
fn an_unbounded_axis_stays_unbounded_beyond_the_cut_limit() -> Result<()> {
    let hidden = quotients();
    // The greatest point is [i + x, y*(i + 2)].
    for (axes, x, y) in [("x <= i and y = 0", 0, 0), ("i <= x <= i + 2 and y <= x", 2, 1)] {
        let map: Relation = format!("{{ A[i] -> B[x,y] : {axes} and {hidden} }}").parse()?;
        assert!(matches!(map.lex_min(), Err(Error::Unbounded)), "{axes}");
        assert!(map.first()?.is_empty()?, "{axes}");
        let last = map.lex_max()?;
        for i in [-1000_i64, -7, 0, 1, 960, 970, 2000] {
            let expected = occupied(i).then(|| Point::new("B", [i + x, y * (i + 2)]));
            assert_eq!(last.evaluate(&Point::new("A", [i]), &Values::new())?, expected, "{i}");
        }
    }
    Ok(())
}

#[test]
fn many_coupled_quotients_compare_exactly() -> Result<()> {
    let clause = format!("A[i] -> B[x] : x >= i and {}", quotients());
    let alone: Relation = format!("{{ {clause} }}").parse()?;
    let first = alone.lex_min()?;
    for i in [-7_i64, 0, 2000] {
        let expected = occupied(i).then(|| Point::new("B", [i]));
        assert_eq!(first.evaluate(&Point::new("A", [i]), &Values::new())?, expected);
    }
    let union: Relation = format!("{{ {clause}; A[i] -> B[x] : x >= 5 }}").parse()?;
    let least = union.lex_min()?;
    for i in [-7_i64, 0, 4, 5, 6, 960, 970, 2000] {
        let expected = Point::new("B", [if occupied(i) { i.min(5) } else { 5 }]);
        assert_eq!(least.evaluate(&Point::new("A", [i]), &Values::new())?, Some(expected), "{i}");
    }
    Ok(())
}

#[test]
fn fixed_floor_bounds_preserve_holes_empty_fibers_and_infinite_sides() -> Result<()> {
    let set: Set = "{ A[x,y] : -5 <= x <= 4 and y = 7*floor(x/3);
        A[x,y] : 8 <= x <= 9 and y = 7*floor(x/3);
        B[x,y] : x >= -5 and y >= floor(x/3);
        C[x,y] : x <= 5 and y <= floor(x/3);
        D[x,y] : y = floor(x/3);
        E[x,y] : 0 <= x <= 1 and floor(x/3) >= 2 }"
        .parse()?;
    let bounds = AxisBounds::new(&set, 1)?;
    let get = |name: &str| bounds.evaluate(name.into(), &Values::new());
    assert_eq!(get("A")?, Some((Some((-14).into()), Some(21.into()))));
    assert_eq!(get("B")?, Some((Some((-2).into()), None)));
    assert_eq!(get("C")?, Some((None, Some(1.into()))));
    assert_eq!(get("D")?, Some((None, None)));
    assert_eq!(get("E")?, None);
    stops(0, || AxisBounds::new(&set, 1));
    Ok(())
}

#[test]
fn per_axis_bounds_keep_the_domain_and_each_infinite_side() -> Result<()> {
    let set: Set =
        "[M,N]->{A[i,j]: 0<=i<N and 0<=j<=N-i; B[i,j]:i=0 and j>=N and j%3=1; C[i,j]: j<=-N}"
            .parse()?;
    let bounds = AxisBounds::new(&set, 1)?;
    let params = at([("N", 6)]);
    assert_eq!(bounds.domain().parameters(), ["M", "N"].map(Name::from));
    assert_eq!(bounds.evaluate("A".into(), &params)?, Some((Some(0.into()), Some(6.into()))));
    assert_eq!(bounds.evaluate("B".into(), &params)?, Some((Some(7.into()), None)));
    assert_eq!(bounds.evaluate("C".into(), &params)?, Some((None, Some((-6).into()))));
    assert_eq!(bounds.evaluate("A".into(), &at([("N", 0)]))?, None);
    assert!(AxisBounds::new(&"{S[]}".parse()?, 0).is_err());
    Ok(())
}

#[test]
fn owned_bound_graphs_preserve_sparse_export_after_bounds_drop() -> Result<()> {
    use icosa::algebra::MatrixLimits;
    let set: Set = "[N] -> { A[i] : -N <= i <= N and i % 3 = 1; B[i] : i >= N }".parse()?;
    let limits = MatrixLimits { max_pieces: 64, max_cells: 4096 };
    let owned = {
        let (domain, lower, upper) = AxisBounds::new(&set, 0)?.into_parts();
        assert_eq!(domain.parameters(), ["N"].map(Name::from));
        [lower.into_graph(), upper.into_graph()]
    };
    let bounds = AxisBounds::new(&set, 0)?;
    for (graph, borrowed) in owned.iter().zip([bounds.lower().graph(), bounds.upper().graph()]) {
        assert_eq!(graph.parameters(), borrowed.parameters());
        assert_eq!(
            graph.sparse_constraint_matrices(limits)?,
            borrowed.sparse_constraint_matrices(limits)?
        );
    }
    Ok(())
}

#[test]
fn explicit_pieces_give_every_output_on_the_entire_domain() -> Result<()> {
    let samples = [-1_000_002_i32, -3, -1, 0, 2, 4, 5, 1_000_003];
    for text in [
        "{ [a,b] -> [floor((b - 2*floor((-a)/4))/5)] }",
        "{ [i,j] -> [(i+1)%2,(j+1)%2] }",
        "[B,A] -> { S[i] -> T[2*i+B,floor((A-i)/5)] : i >= 0 }",
        "[A,B] -> { S[x,y] -> T[z] : 0 = 1 }",
        "{ A[i] -> B[j] : exists (z : 1000003*z <= i <= 1000003*z+4 and j >= z) }",
        "{ A[i] -> B[j] : j >= i and j%3 = 1 }",
        "{ A[i] -> B[j] : j >= i and j >= 0 }",
        "{ A[i] -> B[j] : 2*j = i }",
        // Each output is unique only on the lattice of both congruences.
        "{ [i] -> [x,y] : 0 <= x < 7 and 0 <= y < 5 and (x-y)%7 = 0 and (i-y)%5 = 0 }",
    ] {
        let f = text.parse::<Relation>()?.lex_min()?;
        let prepared = f.prepare()?;
        for ((source, _), pieces) in f.graph().explicit_pieces()? {
            let grid = samples.iter().flat_map(|&a| samples.map(|b| [a, b]));
            for ([i, j], [a, b]) in grid.flat_map(|x| [[-7_i32, 6], [6, -7]].map(|p| (x, p))) {
                if source.arity() == 1 && j != 0 {
                    continue;
                }
                let input = [i, j].map(Int::from)[..source.arity()].to_vec();
                let params = at([("A", a), ("B", b)]);
                let point = Point { space: source.clone(), coordinates: input.clone() };
                let answer = f.evaluate(&point, &params)?;
                assert_eq!(prepared.evaluate(&point, &params)?, answer, "{text} at {input:?}");
                let expected = answer.map(|point| point.coordinates);
                let mut covered = false;
                for piece in &pieces {
                    if let Some(value) = piece.evaluate(&input, &params)? {
                        assert_eq!(Some(value), expected, "{text} at {input:?}");
                        covered = true;
                    }
                }
                assert_eq!(covered, expected.is_some(), "{text} at {input:?}");
            }
        }
    }
    Ok(())
}

#[test]
fn overlapping_guards_must_agree() -> Result<()> {
    let agree = "{ S[i] -> T[floor(i/2)] : -3 <= i <= 2; S[i] -> T[floor(i/2)] : i < 0 }";
    assert!(agree.parse::<Relation>()?.is_single_valued()?);
    let clash = "{ S[i] -> T[floor(i/2)] : -3 <= i <= 2; S[i] -> T[i] : i < 0 }";
    assert!(!clash.parse::<Relation>()?.is_single_valued()?);
    Ok(())
}

#[test]
fn bounds_across_overlaps_and_parameter_dependent_infinity() -> Result<()> {
    let set: Set =
        "[N]->{P[i]:N>0 and -2<=i<=N; P[i]:N>0 and 0<=i<=2*N; P[i]:N<0 and i>=N}".parse()?;
    let bounds = AxisBounds::new(&set, 0)?;
    for (n, expected) in [
        (-3, Some((Some((-3).into()), None))),
        (0, None),
        (1, Some((Some((-2).into()), Some(2.into())))),
        (8, Some((Some((-2).into()), Some(16.into())))),
    ] {
        assert_eq!(bounds.evaluate("P".into(), &at([("N", n)]))?, expected, "N={n}");
    }
    Ok(())
}

#[test]
fn projected_residue_classes_compete_for_both_bounds() -> Result<()> {
    let set: Set =
        "[N]->{T[i,j]:-3<=i<=N<=9 and -4<=j<=6 and i+3*j>=N and j<=2*i+3 and (j-2*i)%4=0}"
            .parse()?;
    for axis in 0..2 {
        let bounds = AxisBounds::new(&set, axis)?;
        for n in -4..=10 {
            let points = grid([-3..=n, -4..=6], |[i, j]| {
                n <= 9 && i + 3 * j >= n && j <= 2 * i + 3 && (j - 2 * i) % 4 == 0
            });
            let values = points.iter().map(|p| p[axis]);
            let limits = values.clone().min().zip(values.max());
            let expected = limits.map(|(l, h)| (Some(l.into()), Some(h.into())));
            assert_eq!(bounds.evaluate("T".into(), &at([("N", n)]))?, expected, "{axis} {n}");
        }
    }
    Ok(())
}

#[test]
fn unbounded_alternatives_override_finite_witnesses() -> Result<()> {
    let graph: Relation = "{A[i] -> B[i]; A[i] -> B[j]:i%2=0 and j<=i-1}".parse()?;
    assert!(matches!(graph.lex_min(), Err(Error::Unbounded)));
    same(&graph.first()?, "{A[i]->B[i]:i%2!=0}")?;
    same(graph.lex_max()?.graph(), "{A[i]->B[i]}")
}

#[test]
fn lexicographic_prefixes_keep_coupled_congruences() -> Result<()> {
    let relation: Relation = "[n] -> { S[i,j] -> T[a,b] :
        1 <= i <= n-2 and 1 <= j <= n and i+2 <= a <= n and 1 <= b <= n
        and a-i >= b-j and a-i >= j-b
        and (a-i+b-j)%4=0 and (a-i-b+j)%4=0 }"
        .parse()?;
    let extrema = [relation.lex_min()?, relation.lex_max()?];
    for n in [3, 4, 7] {
        for [i, j] in grid([1..=n, 1..=n], |_| true) {
            let targets = grid([i + 2..=n, 1..=n], |[a, b]| {
                let (x, y) = (a - i + b - j, a - i - b + j);
                x >= 0 && y >= 0 && x % 4 == 0 && y % 4 == 0
            });
            check_extrema(&extrema, &at([("n", n)]), [i, j], &targets)?;
        }
    }
    Ok(())
}

#[test]
fn overlapping_tuple_images_split_only_where_the_order_changes() -> Result<()> {
    let relation: Relation = "{ S[i,j] -> T[i+1,j-1] : i<=j;
        S[i,j] -> T[i+1,j+1] : i>=j; S[i,j] -> T[i,j] : i=j }"
        .parse()?;
    let extrema = [relation.lex_min()?, relation.lex_max()?];
    let params = Values::new();
    check_extrema(&extrema, &params, [-1, 0], &[[0, -1]])?;
    check_extrema(&extrema, &params, [0, 0], &[[1, -1], [1, 1], [0, 0]])?;
    check_extrema(&extrema, &params, [1, 0], &[[2, 1]])
}

#[test]
fn a_long_staircase_of_overlapping_clauses_has_a_minimum() -> Result<()> {
    let n = 224;
    let steps: Vec<_> = (0..n).map(|k| format!("A[i] -> B[{k}] : 0 <= i <= {k}")).collect();
    let least = format!("{{ {} }}", steps.join("; ")).parse::<Relation>()?.lex_min()?;
    for i in [-1, 0, 1, n / 2, n - 1, n] {
        let value = (0..n).contains(&i).then(|| Point::new("B", [i]));
        assert_eq!(least.evaluate(&Point::new("A", [i]), &Values::new())?, value, "{i}");
    }
    Ok(())
}

#[test]
fn a_projected_floor_can_be_redundant_after_other_eliminations() -> Result<()> {
    let relation: Relation = "{ [n] -> [i] : exists (a,b,c :
        0<=i-32*a-8*b<=7 and 0<=b<=3 and 8*c<n-32*a
        and i<n and 0<=c<=3 and c>=-4*a) }"
        .parse()?;
    same(relation.lex_max()?.graph(), "{[n]->[n-1]:n>=1}")?;
    same(relation.lex_min()?.graph(), "{[n]->[0]:n>=1}")
}

#[test]
fn simplification_preserves_signed_wide_residue_fibers() -> Result<()> {
    let set: Set = "{S[i,j]: -4<=i<=4 and -4<=j<=4 and (i-j-1)%65537=0 and
        (3*j+2*i-1)%7=0 and i+j!=-1}"
        .parse()?;
    let simple = set.simplify()?;
    assert_eq!(simple.lex_min(&Values::new())?, vec![Point::new("S", [-2, -3])]);
    assert_eq!(simple.count(&Values::new())?, 1.into());
    Ok(())
}

fn path_targets(size: i64, [i, j]: [i64; 2]) -> Vec<[i64; 2]> {
    let starts = i < 2 * j && j < 2 * i && i + 2 * j <= 3 * size - 3 && 2 * i + j <= 3 * size - 3;
    let ends = |[x, y]: [i64; 2]| {
        x.max(y) <= size && x < 2 * y && x <= 3 * y - 4 && y < 2 * x && 4 * y <= 11 * x - 13
    };
    let counts = grid([0..=size, 0..=size / 3, 0..=size / 3], |steps| starts && steps != [0; 3]);
    let end = |[diagonal, horizontal, vertical]: [i64; 3]| {
        [i + 3 * horizontal + diagonal, j + 3 * vertical + diagonal]
    };
    counts.into_iter().map(end).filter(|&target| ends(target)).collect()
}

#[test]
fn path_extrema_share_the_step_counts_across_both_outputs() -> Result<()> {
    // Positive-length paths with steps (3,0), (0,3), (1,1). Each end
    // of the path has its own polygon, both depending on the same n.
    let paths: Relation = "[n]->{S[i,j]->T[x,y]: i<2*j and j<2*i and i<=n and j<=n
        and i+2*j<=3*n-3 and 2*i+j<=3*n-3
        and x<2*y and x<=n and x<=3*y-4 and y<2*x and y<=n and 4*y<=11*x-13
        and exists (a,b,c,k: x=i+3*a+c and y=j+3*b+c and a>=0 and b>=0 and c>=0
        and a+b+c=k and k>0)}"
        .parse()?;
    let extrema = [paths.lex_min()?, paths.lex_max()?];
    for n in [0, 2, 5, 9] {
        for input in grid([0..=n, 0..=n], |_| true) {
            check_extrema(&extrema, &at([("n", n)]), input, &path_targets(n, input))?;
        }
    }
    Ok(())
}

#[test]
fn symbolic_minimum_reports_an_interrupted_request_inside_the_query() -> Result<()> {
    let relation: Relation = "{ S[i]->T[x,y]: i>=0 and 2*x=i and y>=x and (x+y)%3=0 }".parse()?;
    let full = Request::default();
    full.run(|| relation.lex_min())?;
    assert!(full.total() > 0);
    for limit in 0..full.total() {
        let short = Request::new(Some(limit), None);
        let result = short.run(|| {
            let error = relation.lex_min().unwrap_err();
            assert_eq!(error, Error::Limit(Limit::Work), "{limit}");
            Ok(())
        });
        assert_eq!(result, Err(Error::Limit(Limit::Work)));
        assert_eq!(short.total(), limit);
    }
    Ok(())
}

#[test]
fn symbolic_cuts_keep_empty_fibers_and_unbounded_directions_distinct() -> Result<()> {
    let r: Relation = "{ S[i]->T[x,y]: 2*x=i and y>=x and (x+y)%3=0 }".parse()?;
    let first = r.lex_min()?;
    assert!(matches!(r.lex_max(), Err(Error::Unbounded)));
    assert!(r.last()?.is_empty()?);
    for i in -18_i32..=18 {
        let x = i / 2;
        let expected = (i % 2 == 0).then(|| Point::new("T", [x, x + (-2 * x).rem_euclid(3)]));
        assert_eq!(first.evaluate(&Point::new("S", [i]), &Values::new())?, expected);
    }
    Ok(())
}

#[test]
fn coupled_maximum_respects_the_lattice_and_the_shared_witness() -> Result<()> {
    let relation: Relation = "[N]->{S[i]->T[x,y]:
        -N<=i<=N and -2*N<=x<=N and -N<=y<=2*N and
        exists (q: -N<=q<=N and 11*q>=x+5*i and 11*q<=y+2*N
                and x+2*y-3>=i+3*q) and (x-y+3*i)%6=0}"
        .parse()?;
    let last = relation.lex_max()?;
    for n in [0, 1, 2, 4, 8] {
        for i in -n..=n {
            let targets = grid([-2 * n..=n, -n..=2 * n], |[x, y]| {
                (x - y + 3 * i) % 6 == 0
                    && (-n..=n).any(|q| {
                        11 * q >= x + 5 * i && 11 * q <= y + 2 * n && x + 2 * y - 3 >= i + 3 * q
                    })
            });
            let best = targets.last().map(|&target| Point::new("T", target));
            assert_eq!(last.evaluate(&Point::new("S", [i]), &at([("N", n)]))?, best);
        }
    }
    let n = 1_000_000_002;
    let best = last.evaluate(&Point::new("S", [0]), &at([("N", n)]))?;
    assert_eq!(best, Some(Point::new("T", [n, 2 * n])));
    Ok(())
}

#[test]
fn infinite_fibers_require_an_integer_point_and_visible_motion() -> Result<()> {
    let map: Relation = "[N] -> { A[i] -> B[x,y] : x+y=i and x >= 0 and x != i
                                    and x % 7 = 3 and i % 2 = 0 and i < N;
                 A[i] -> C[x] : 0 <= x <= N;
                 D[i] -> B[x,y] : 2*x=i and y <= x;
                 E[i] -> C[x] : exists q : q >= i and x = i;
                 F[i] -> S[]; G[i] -> C[x] : false }"
        .parse()?;
    let infinite = map.infinite_fibers()?;
    same(&infinite, "[N] -> { A[i] : i < N and i % 2 = 0; D[i] : i % 2 = 0 }")?;
    assert_eq!(infinite.spaces().len(), 5);
    Ok(())
}

#[test]
fn a_floor_witness_can_move_with_an_unbounded_output() -> Result<()> {
    let map: Relation = "{ [A[i] -> B[j]] -> C[x,y] : x >= i and y = floor(x/5) and j < i;
                   [A[i] -> B[j]] -> C[x,y] : 0 <= x < j and y = floor(x/5) }"
        .parse()?;
    same(&map.infinite_fibers()?, "{ [A[i] -> B[j]] : j < i }")
}

#[test]
fn parametric_vertices_reconstruct_bounded_fibers() -> Result<()> {
    let set: Set = "[M,N]->{ P[x,y]: x>=0 and y>=0 and 2*x+y<=N and x+2*y<=N }".parse()?;
    let vertices = ParametricVertex::enumerate(&set)?;
    for n in [-1, 0, 1, 2, 5] {
        let mut actual = vec![];
        for v in &vertices {
            assert_eq!(v.domain.parameters(), ["M", "N"].map(Name::from));
            actual.extend(v.evaluate(&at([("N", n)]))?);
        }
        actual.sort();
        actual.dedup();
        let fiber = poly(&[[1, 0, 0], [0, 1, 0], [-2, -1, n], [-1, -2, n]])?;
        let mut expected = fiber.generators()?.vertices;
        expected.sort();
        assert_eq!(actual, expected);
    }
    Ok(())
}

#[test]
fn vertices_distinguish_flat_spaces_from_nonconvex_sets() -> Result<()> {
    let line: Set = "[N]->{A[x,y]:x-y=N}".parse()?;
    assert_eq!(ParametricVertex::enumerate(&line)?.len(), 0);
    let ray: Set = "[N]->{A[x,y]:x-y=N and x>=N}".parse()?;
    let vertices = ParametricVertex::enumerate(&ray)?;
    let coordinates = vertices[0].evaluate(&at([("N", -3)]))?.unwrap();
    assert_eq!(coordinates[0].to_integer(), (-3).into());
    assert_eq!(coordinates[1].to_integer(), 0.into());
    let scalar: Set = "{A[]}".parse()?;
    assert_eq!(ParametricVertex::enumerate(&scalar)?.len(), 1);
    let sparse: Set = "{A[i]:i%3=1}".parse()?;
    assert!(matches!(ParametricVertex::enumerate(&sparse), Err(Error::Unsupported(_))));
    Ok(())
}

#[test]
fn unbounded_second_axis_after_a_periodic_maximum() -> Result<()> {
    let map: Relation = "[] -> { [_a0,_a1] -> [_b0,_b1,_b2] : exists (_q0,_q1 :
        256+1*_a0-256*_q0 >= 0 and 1022-1*_b0-256*_b2+256*_q0 >= 0 and
        1023-1*_b0+256*_b2+256*_q1 >= 0 and -1023+1*_b0-256*_q1 >= 0) }"
        .parse()?;
    assert!(matches!(map.lex_max(), Err(Error::Unbounded)));
    assert!(map.last()?.is_empty()?);
    Ok(())
}

#[test]
fn an_affine_hull_needs_no_solver_workspace() -> Result<()> {
    let set: Set = "{A[i,j]:i=j and 0<=i<=9}".parse()?;
    let request = Request::default().with_workspace_limit(0);
    let hull = request.run(|| set.affine_hull())?;
    assert!(hull.is_equal(&"{A[i,j]:i=j}".parse()?)?);
    assert_eq!(request.peak_workspace_bytes(), 0);
    Ok(())
}
