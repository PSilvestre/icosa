mod cost;
mod geometry;
mod products;
mod projection;
#[cfg(icosa_diagnostics)]
mod reference;
mod unions;
mod weighted;

use super::{at, grid, stops};
use icosa::runtime::with_budget;
use icosa::{
    Error, Int, Relation, Result, Set, Space, Values, algebra::PiecewisePolynomial, runtime::Limit,
};
use std::collections::BTreeMap;

/// Sum a product of coordinates over enumerated points.
fn total<const N: usize>(points: &[[i64; N]], axes: &[usize]) -> Int {
    points.iter().map(|p| axes.iter().map(|&i| p[i]).product::<i64>()).sum::<i64>().into()
}

/// Check the symbolic moment over each list of `axes` against the points at each binding.
fn check_moments<const P: usize, const N: usize>(
    set: &Set,
    moments: &[&[usize]],
    bindings: impl IntoIterator<Item = [(&'static str, i64); P]>,
    points: impl Fn([i64; P]) -> Vec<[i64; N]>,
) -> Result<()> {
    let sums = moments.iter().map(|axes| set.moment(axes)).collect::<Result<Vec<_>>>()?;
    for binding in bindings {
        let points = points(binding.map(|(_, value)| value));
        for (axes, sum) in moments.iter().zip(&sums) {
            let expected = total(&points, axes);
            assert_eq!(sum.evaluate(&at(binding))?, expected, "{axes:?} at {binding:?}: {set}");
        }
    }
    Ok(())
}

/// Check the largest value of a moment, or the error, for each row.
fn check_maxima<const N: usize>(rows: [(&str, &[usize], Result<i128>); N]) -> Result<()> {
    for (source, axes, expected) in rows {
        let moment = source.parse::<Set>()?.moment(axes)?;
        assert_eq!(moment.maximum(), expected.map(Int::from), "{source}");
    }
    Ok(())
}

#[test]
fn shifted_floor_unions_count_visible_points_in_one_pass() -> Result<()> {
    let boxes = (0..8)
        .map(|i| {
            let t = format!("y-2*floor((x+{})/3)+{}", 3 * i, 2 * i);
            format!("T[x,y]:{i}<=x<N+{i} and {i}<={t}<N+{i}")
        })
        .collect::<Vec<_>>();
    let set: Set = format!("[N]->{{{}}}", boxes.join(";")).parse()?;
    let count = with_budget(5000, || set.cardinality())?.unwrap();
    for n in [1_i64, 3, 1000] {
        assert_eq!(count.evaluate(&parameter(n))?, (n * n + 7 * (2 * n - 1)).into());
    }
    stops(1, || set.cardinality());
    Ok(())
}

#[test]
fn shared_nested_floors_preserve_each_residue_guard() -> Result<()> {
    let set = "[N]->{
        T[x,y]:-9<=x<N and exists(q:0<=x-3*q<=1 and y=q+floor(q/2));
        T[x,y]:-4<=x<N and exists(q:0<=2-x-3*q<=2 and y=-q+floor((-q)/2))
    }"
    .parse()?;
    check_moments(&set, &[&[], &[1]], (-10..=10).map(|n| [("N", n)]), |[n]| {
        (-9..n)
            .filter(|x| *x >= -4 || x.rem_euclid(3) <= 1)
            .map(|x| {
                let q = x.div_euclid(3);
                [x, q + q.div_euclid(2)]
            })
            .collect()
    })
}

#[test]
fn interval_counts_merge_witnesses_and_pieces_on_each_visible_line() -> Result<()> {
    use icosa::algebra::{BasicPiece, Dim, LinearForm, Test};
    let width = Int::from(1) << 100usize;
    let line = |sign: i32| {
        let k = Int::from(sign);
        let terms = vec![(Dim::Input(1), k.clone()), (Dim::Local(0), -&width * k)];
        let constant = if sign > 0 { Int::from(1) } else { &width + 1 };
        (LinearForm { constant, terms }, Test::Nonnegative)
    };
    let mut constraints = vec![line(1), line(-1)];
    for dim in [Dim::Local(0), Dim::Input(0)] {
        for k in [-1, 1] {
            let terms = vec![(dim, k.into())];
            constraints.push((LinearForm { constant: 1.into(), terms }, Test::Nonnegative));
        }
    }
    let piece = BasicPiece { locals: vec![None], constraints };
    let band = Set::from_basic_spaces(&[], [(&Space::tuple("A", 2)?, [piece.clone(), piece])])?;
    let tail: Set = format!("{{ A[0,x] : {} <= x <= {} }}", &width * 3, &width * 3 + 2).parse()?;
    let set = band.union(&tail);
    // Each of three lines covers [-width-1, 2*width+1]. Only one has a tail.
    let expected = &width * 9 + 12;
    let params = Values::new();
    assert_eq!(set.count(&params)?, expected);
    let count = set.moment(&[])?;
    assert_eq!(count.evaluate(&params)?, expected);
    assert_eq!(count.maximum()?, expected);
    stops(1, || set.cardinality());
    Ok(())
}

#[test]
fn projected_intervals_preserve_exclusions_on_visible_and_hidden_axes() -> Result<()> {
    let set: Set = "{ A[i,j] : -1<=j<=1 and i!=1500000 and exists(t:
        0<=t<=2 and j!=t and 1000000*t<=i<=1000000*t+1000001) }"
        .parse()?;
    // At j = -1, 0, 1 the union covers three, two adjacent, or two separated intervals.
    let expected = (3_000_001 + 2_000_001 + 2_000_004).into();
    assert_eq!(set.cardinality()?.evaluate(&Values::new())?, expected);
    assert_eq!(set.count(&Values::new())?, expected);
    Ok(())
}

#[test]
fn an_empty_axis_decides_the_count_next_to_an_unbounded_one() -> Result<()> {
    let gaps = "0<=z<=20 and exists(e: 0<=e<=6 and 0<=z-3*e<=1)";
    for (tests, expected) in [
        ("x>=0 and 0<=y<=50 and y%4=1 and y%6=0", Ok(0.into())),
        ("x>=0 and x%2!=0 and x%2!=1 and 0<=y<=50", Ok(0.into())),
        ("x>=0 and 0<=y<=50 and y%4=1", Err(Error::Unbounded)),
    ] {
        let set: Set = format!("{{ A[x,y,z] : {tests} and {gaps} }}").parse()?;
        assert_eq!(set.count(&Values::new()), expected, "{tests}");
        assert_eq!(set.sum(1, &Values::new()), expected, "{tests}");
    }
    Ok(())
}

#[test]
fn interval_counts_split_around_excluded_points() -> Result<()> {
    let set: Set = "{ A[i] : 0<=i<2048 and i!=555 and exists(q : 256*q<=i<=256*q+99) }".parse()?;
    assert!(with_budget(1, || set.cardinality())?.is_none());
    assert_eq!(set.count(&Values::new())?, 799.into());
    let set = set.union(&"{ A[2048] }".parse()?);
    assert_eq!(set.cardinality()?.evaluate(&Values::new())?, 800.into());
    let filled = set.union(&"{ A[555]; A[556] }".parse()?);
    assert_eq!(filled.count(&Values::new())?, 801.into());
    Ok(())
}

#[test]
fn interval_counts_exclude_points_before_merging_witnesses() -> Result<()> {
    use std::fmt::Write;
    let mut holes = String::new();
    for k in 0..24 {
        write!(&mut holes, " and i!={k}").unwrap();
    }
    let set: Set = format!(
        "{{A[i,j]: -512<=i<=512 and -1<=j<=1 and j!=0 {holes}
        and exists(q: 256q<=i<=256q+260 and i!=256q); A[0,1]}}"
    )
    .parse()?;
    // At a multiple of 256 the preceding witness still supplies the point.
    assert_eq!(set.cardinality()?.evaluate(&Values::new())?, (2 * (1025 - 24) + 1).into());
    Ok(())
}

#[test]
fn projected_exclusions_keep_attainable_endpoints_and_skip_impossible_holes() -> Result<()> {
    let set: Set = "{ A[i] : exists(q : 0<=q<200 and 512q<=i<=512q+512
        and i!=512q and i!=102400 and i-q!=102401 and i+q!=-1 and q!=-1);
        A[1] }"
        .parse()?;
    // At every internal boundary the previous interval supplies the point.
    assert_eq!(set.count(&Values::new())?, 102_399.into());
    Ok(())
}

#[test]
fn separated_bands_factor_different_widths_without_counting_overlaps_twice() -> Result<()> {
    let set: Set = "{ A[i,j] : 0<=j<1000000 and exists(q : 0<=q<4 and 1000q<=i<=1000q+998);
        A[i,j] : 0<=j<1000000 and 3000<=i<=5000;
        A[i,j] : 0<=j<=3 and 6000<=i<=9000;
        A[i,j] : 2<=j<=4 and 9000<=i<=10000 }"
        .parse()?;
    // The last two bands share two points on i = 9000.
    let expected = 4998_i64 * 1_000_000 + 3001 * 4 + 1001 * 3 - 2;
    assert_eq!(set.count(&Values::new())?, expected.into());
    Ok(())
}

#[test]
fn histogram_unions_prefixes_and_keeps_suffix_order() -> Result<()> {
    let set: Set = "[N]->{A[i,j]:0<=j<=i<N;A[i,0]:1<=i<=N;B[0,0]}".parse()?;
    let p = parameter(4);
    let expected = [(0, 6), (1, 3), (2, 2), (3, 1)].map(|(key, n)| (vec![key.into()], n.into()));
    assert_eq!(set.histogram(1, &p, 50)?, BTreeMap::from(expected));
    assert_eq!(set.histogram(0, &p, 50)?, BTreeMap::from([(vec![], 12.into())]));
    assert!(matches!(set.histogram(1, &p, 3), Err(Error::Limit(Limit::Argument("points")))));
    assert!(matches!(set.histogram(3, &p, 50), Err(Error::Invalid(_))));
    Ok(())
}

#[test]
fn sparse_groups_only_enumerate_the_keys() -> Result<()> {
    let set: Set =
        "{A[i,j]:0<=i<1000000000 and -1000003<=j<=1000003 and j%1000003=0; A[0,500000000]}"
            .parse()?;
    let params = Values::new();
    let groups = set.histogram(1, &params, 50)?;
    assert_eq!(groups.len(), 4);
    assert_eq!(groups[&vec![0.into()]], 1_000_000_000.into());
    for source in ["{A[i,0]:i>=0}", "{A[i]:i<=0}"] {
        assert_eq!(source.parse::<Set>()?.histogram(1, &params, 50), Err(Error::Unbounded));
    }
    let scalar: Set = "{A[]}".parse()?;
    assert_eq!(scalar.histogram(0, &params, 1)?, BTreeMap::from([(vec![], 1.into())]));
    assert!("{A[]:0=1}".parse::<Set>()?.histogram(0, &params, 1)?.is_empty());
    Ok(())
}

fn parameter(n: i64) -> Values {
    at([("N", n)])
}

#[test]
fn symbolic_fibers_keep_input_order_and_distinct_output_spaces() -> Result<()> {
    let map: Relation = "[N]->{K[i,j]->A[x]:i<=x<j and x<N;
        K[i,j]->A[i]:i<j and i<N; K[i,j]->B[i]:i<j}"
        .parse()?;
    let fibers = map.fibers(&["lo".into(), "hi".into()])?;
    let count = fibers.cardinality()?;
    for (lo, hi, expected) in [(2, 6, 3), (6, 7, 1), (6, 2, 0)] {
        let p = at([("lo", lo), ("hi", hi), ("N", 4)]);
        assert_eq!(count.evaluate(&p)?, expected.into());
        assert_eq!(fibers.points(&p, 16)?.len(), expected);
    }
    Ok(())
}

#[test]
fn symbolic_sums_over_fibers_keep_key_and_weight_parameters() -> Result<()> {
    let map: Relation = "{A[i]->B[j]:0<=j<i; A[i]->B[0]:i>0}".parse()?;
    let fibers = map.fibers(&["K".into()])?;
    let weights = "[S]->{B[j]->[S-j]:j<=2; B[j]->[S-j]:j>=1; B[-1]->[7]}".parse()?;
    let sums = fibers.weighted(&weights)?;
    let squares = fibers.moment(&[0, 0])?;
    for k in -1_i64..=8 {
        let expected: i64 = (0..k).map(|j| j * j).sum();
        assert_eq!(squares.evaluate(&at([("K", k)]))?, expected.into());
        for s in [-3, 0, 7] {
            let expected: i64 = (0..k).map(|j| s - j).sum();
            assert_eq!(sums.evaluate(&at([("K", k), ("S", s)]))?, expected.into());
        }
    }
    Ok(())
}

#[test]
fn every_nonempty_fiber_needs_unambiguous_weights() -> Result<()> {
    let map: Relation = "{A[i]->B[j]:0<=j<i}".parse()?;
    let fibers = map.fibers(&["K".into()])?;
    for weights in ["[K]->{B[j]->[1]:K!=2}", "[K]->{B[j]->[1]; B[1]->[2]:K=2}"] {
        let graph = weights.parse()?;
        assert!(matches!(fibers.weighted(&graph), Err(Error::Invalid(_))));
    }
    let valid = "[K]->{B[j]->[1]:K>0}".parse()?;
    assert_eq!(fibers.weighted(&valid)?.evaluate(&at([("K", 0)]))?, 0.into());
    Ok(())
}

#[test]
fn symbolic_fibers_reject_ambiguous_keys_and_report_infinite_counts() -> Result<()> {
    let map: Relation = "[N]->{K[i,j]->A[i]}".parse()?;
    let x = icosa::Name::from("x");
    for names in [&[x][..], &[x, x], &[x, "N".into()], &[x, icosa::Name::ANONYMOUS]] {
        assert!(matches!(map.fibers(names), Err(Error::Invalid(_))));
    }
    let mixed: Relation = "{A[i]->X[i]; B[i]->X[i]}".parse()?;
    assert!(matches!(mixed.fibers(&[x]), Err(Error::Invalid(_))));
    let infinite: Relation = "{A[i]->X[j]:j>=i}".parse()?;
    assert!(matches!(infinite.fibers(&[x])?.cardinality(), Err(Error::Unbounded)));
    Ok(())
}

#[test]
fn independent_intervals_factor_out_of_symbolic_cone_sums() -> Result<()> {
    let map: Relation = "{K[n]->T[a,x,b,y,c,d]:0<=x and 0<=y and 1000003*x+618031*y<=n
        and 0<=a<n and 1<=b<=3 and 0<=c<2 and 0<=d<2}"
        .parse()?;
    let set = map.fibers(&["N".into()])?;
    let count = set.cardinality()?;
    let moment = set.moment(&[0, 2])?;
    for (n, triangle) in
        [(-1, 0), (0, 1), (1, 1), (618_031, 2), (1_000_000_000_000, 809_019_788_683_i128)]
    {
        let width = i128::from(n.max(0));
        let size = triangle * 12 * width;
        assert_eq!(count.evaluate(&parameter(n))?, size.into());
        assert_eq!(moment.evaluate(&parameter(n))?, (size * (width - 1)).into());
    }
    Ok(())
}

#[test]
fn triangular_million_and_higher_moments() -> Result<()> {
    let triangle: Set = "[N]->{T[i,j]:0<=j<=i<N}".parse()?;
    let count = triangle.cardinality()?;
    assert_eq!(count.pieces().len(), 1);
    assert_eq!(count.pieces().next().unwrap().1.terms().count(), 2);
    for n in [-3_i64, 0, 1, 3, 1_000_000] {
        let m = n.max(0);
        let expected = (m * (m + 1) / 2).into();
        assert_eq!(count.evaluate(&parameter(n))?, expected);
        assert_eq!(triangle.count(&parameter(n))?, expected);
        assert_eq!(triangle.sum(1, &parameter(n))?, ((m - 1) * m * (m + 1) / 6).into());
    }
    let tetra: Set = "[N]->{T[i,j,k]:0<=k<=j<=i<N}".parse()?;
    check_moments(&tetra, &[&[], &[0, 1, 1, 2]], (-1..=8).map(|n| [("N", n)]), |[n]| {
        grid([0..=n - 1, 0..=n - 1, 0..=n - 1], |[i, j, k]| k <= j && j <= i)
    })
}

#[test]
fn guards_are_disjoint_and_overlaps_count_once() -> Result<()> {
    let set: Set = "[N]->{A[i]:0<=i<N and i%3=1; A[i]:-N<=i<=N and i%2=0; B[]:N>4}".parse()?;
    let total = set.cardinality()?;
    for i in -7..=20 {
        let p = parameter(i);
        let mut active = 0;
        for (guard, _) in total.pieces() {
            active += guard.points(&p, 1)?.len();
        }
        assert!(active <= 1);
        assert_eq!(total.evaluate(&p)?, set.points(&p, 100)?.len().into());
    }
    Ok(())
}

fn card(src: &str) -> Result<PiecewisePolynomial> {
    src.parse::<Set>()?.cardinality()
}

#[test]
fn exact_maxima_over_parameters() -> Result<()> {
    assert!(matches!(card("[N]->{T[i]: i>=N}"), Err(Error::Unbounded)));
    check_maxima([
        ("[N]->{T[i,j]:0<=j<=i<N<=1000000}", &[], Ok(500_000_500_000)),
        ("[N]->{T[i,j]:0<=i<N and 0<=j<1000000-N}", &[], Ok(250_000_000_000)),
        ("[N]->{T[i]:N-5<=i<=N}", &[], Ok(6)),
        ("[N,M]->{T[i,j]:0<=i<N<=1000000 and 0<=j<M<=1000000}", &[], Ok(1_000_000_000_000)),
        ("[N]->{T[i]:0<=i<N<=10000000000 and i%1000003=0}", &[], Ok(10_000)),
        ("[N]->{T[i,j]:0<=j<=i<N<=100 and j%3=1}", &[], Ok(1_683)),
        ("[N]->{T[i]:0<=i<N and N<=0}", &[], Ok(0)),
        ("[N]->{T[i,j]:i=-N and j=N}", &[0, 1], Ok(0)),
        ("[N]->{T[i]:0<=i<N}", &[], Err(Error::Unbounded)),
        ("[N]->{T[i,j]:0<=j<=i<N}", &[], Err(Error::Unbounded)),
        ("[N,M]->{T[i,j]:0<=i<N and 0<=j<M}", &[], Err(Error::Unbounded)),
    ])
}

#[test]
fn many_affine_slices_match_independent_enumeration() -> Result<()> {
    for seed in 0_i64..32 {
        let a = seed % 5 - 2;
        let b = 1 + seed * 3 % 4;
        let d = 1 + seed * 7 % 5;
        let c = seed * 19 % 7;
        let src = format!(
            "[N]->{{T[i,j]:-3<=i<=N and -5<=j<=7 and {a}*i+{b}*j>=N and j<=2*i+3 and (j-{c}*i)%{d}=0}}"
        );
        let set: Set = src.parse()?;
        let sizes = [-3, -1, 0, 1, 3, 5];
        let points = |[n]: [i64; 1]| {
            grid([-3..=n, -5..=7], |[i, j]| {
                a * i + b * j >= n && j <= 2 * i + 3 && (j - c * i) % d == 0
            })
        };
        check_moments(&set, &[&[], &[0, 1]], sizes.map(|n| [("N", n)]), points)?;
        for n in sizes {
            let (params, points) = (parameter(n), points([n]));
            assert_eq!(set.count(&params)?, points.len().into(), "{src}, N={n}");
            for axis in [0, 1] {
                assert_eq!(set.sum(axis, &params)?, total(&points, &[axis]), "{src}, N={n}");
            }
        }
    }
    Ok(())
}

#[test]
fn signed_and_mixed_maxima_respect_the_parameter_domain() -> Result<()> {
    check_maxima([
        ("[N]->{T[-1]}", &[0], Ok(-1)),
        ("[N]->{T[-1]:N>0}", &[0], Ok(0)),
        // The largest pair (8,8) has only 8 points. (5,8) gives 10.
        ("[M,N]->{T[i,j]:0<=i<M<=8 and 0<=j and 3*j<=N-M and N<=8}", &[], Ok(10)),
        ("[M,N]->{T[M,N]}", &[0, 1], Err(Error::Unbounded)),
    ])?;
    let cubic = "[M,N]->{T[M,N]}".parse::<Set>()?.moment(&[0, 0, 0, 1, 1, 1])?;
    assert!(matches!(cubic.maximum(), Err(Error::Unsupported(_))));
    Ok(())
}

#[test]
fn sparse_and_dense_local_witnesses_count_each_point_once() -> Result<()> {
    let sparse: Set = "{S[i]:0<=i<=1000003000000 and i%1000003000000=0 and exists(z : 1000003*z<=i<=1000003*z+4)}".parse()?;
    assert_eq!(sparse.count(&Values::new())?, 2.into());
    let dense: Set =
        "{S[i]:0<=i<=1000003000000 and exists(z : 1000003*z<=i<=1000003*z+4)}".parse()?;
    assert_eq!(dense.count(&Values::new())?, 5_000_001.into());
    let param = "[N]->{S[i]:0<=i<=N and exists(z : 1000003*z<=i<=1000003*z+4)}";
    assert_eq!(card(param)?.evaluate(&parameter(1_000_003_000_000))?, 5_000_001.into());
    let many = "[N]->{S[i]:0<=i<N and exists(z: i<=1000003*z<=i+2000006)}";
    assert_eq!(card(many)?.evaluate(&parameter(100))?, 100.into());
    Ok(())
}

#[test]
fn many_supports_on_unbounded_witnesses_count_each_visible_point_once() -> Result<()> {
    let supports: Vec<_> = (1..=127)
        .map(|k| format!("2*x + 3*y + 5*z >= {k}*i and 3*x + 5*y + 2*z <= 100 + {k}*i"))
        .collect();
    let supports = supports.join(" and ");
    let set: Set = format!("{{ T[i] : 0 <= i <= 9 and exists(x, y, z : {supports}) }}").parse()?;
    assert_eq!(set.count(&Values::new())?, 10.into());
    assert_eq!(set.sum(0, &Values::new())?, 45.into());
    Ok(())
}

#[test]
fn two_parameter_moments_under_reordered_assumptions() -> Result<()> {
    let set: Set = "[N,M]->{T[i,j]:-3<=i<=N and -2<=j<=M and -i+3*j>=N-M and j%3=0}".parse()?;
    let context: Set = "[M,N]->{:-2<=N<=5 and -2<=M<=5 and N+M<=5}".parse()?;
    let folded = set.assuming(&context)?;
    let assumed = |[n, m]: [i64; 2]| (-2..=5).contains(&n) && (-2..=5).contains(&m) && n + m <= 5;
    let points = |[n, m]: [i64; 2]| {
        grid([-3..=n, -2..=m], |[i, j]| assumed([n, m]) && -i + 3 * j >= n - m && j % 3 == 0)
    };
    let bindings = grid([-3..=6, -3..=6], |_| true);
    let named = bindings.iter().map(|&[n, m]| [("N", n), ("M", m)]);
    check_moments(&folded, &[&[0]], named, points)?;
    let best = bindings.iter().map(|&binding| total(&points(binding), &[0])).max();
    assert_eq!(Some(folded.moment(&[0])?.maximum()?), best);
    Ok(())
}

#[test]
fn million_period_weighted_lattice_triangles() -> Result<()> {
    let triangle: Set = "[N]->{T[i,j]:0<=j<=i<N and j%1000003=0}".parse()?;
    let poly = triangle.cardinality()?;
    let sum = triangle.moment(&[1])?;
    for n in [-5_i64, 0, 1, 1_000_003, 5_000_099, 1_000_000_000_000] {
        let m = 1_000_003_i128;
        let k = i128::from((n - 1).max(0)) / m;
        let n128 = i128::from(n.max(0));
        let expected = (k + 1) * n128 - m * k * (k + 1) / 2;
        let first = m * k * (k + 1) * n128 / 2 - m * m * k * (k + 1) * (2 * k + 1) / 6;
        assert_eq!(poly.evaluate(&parameter(n))?, expected.into());
        assert_eq!(triangle.count(&parameter(n))?, expected.into());
        assert_eq!(sum.evaluate(&parameter(n))?, first.into());
        assert_eq!(triangle.sum(1, &parameter(n))?, first.into());
    }
    Ok(())
}

#[test]
fn signed_rational_trapezoids_match_their_lattice_points() -> Result<()> {
    for (a, m) in [(2, 19), (-13, 31), (57, 101), (5741, 13860)] {
        let source = format!("[N,M]->{{T[i,j]:-19<=3*i<=N and -8<=j and {m}*j<={a}*i+M}}");
        let bindings = [-20, -8, 0, 14, 27].map(|n| [("N", n), ("M", 3 * n - 5)]);
        let axes = [&[][..], &[0], &[1], &[0, 1], &[1, 1], &[0, 1, 1]];
        check_moments(&source.parse()?, &axes, bindings, |[n, offset]| {
            grid([-6..=9, -8..=20], |[i, j]| 3 * i <= n && m * j <= a * i + offset)
        })?;
    }
    Ok(())
}

#[test]
fn a_strip_between_two_slopes_can_miss_every_lattice_point() -> Result<()> {
    let strip: Set = "[N,K,M]->{T[i,j]:N<=3*i<=K and -M-17*i<=29*j and 31*j<=M-13*i}".parse()?;
    // The first three intervals contain no multiple of 3. The next one is a single multiple.
    let ends = [(1, 2), (-5, -4), (4, 4), (3, 3), (-2, 4), (-20, 22)];
    let bindings = ends.map(|(n, k)| [("N", n), ("K", k), ("M", 40)]);
    let axes = [&[][..], &[0], &[1], &[0, 1], &[0, 1, 1]];
    check_moments(&strip, &axes, bindings, |[n, k, m]| {
        grid([-7..=7, -8..=8], |[i, j]| {
            (n..=k).contains(&(3 * i)) && -m - 17 * i <= 29 * j && 31 * j <= m - 13 * i
        })
    })
}

#[test]
fn products_of_different_floors_match_their_lattice_points() -> Result<()> {
    let two: Set = "[N,M]->{T[i,j,k]:0<=i<=N and 0<=3*j<=i+M and 0<=5*k<=2*i+7}".parse()?;
    // A negative M leaves the first strips without points.
    let bindings = [(-1, 4), (0, -1), (7, -5), (12, -12), (16, 2)];
    let bindings = bindings.map(|(n, m)| [("N", n), ("M", m)]);
    let axes = [&[][..], &[0], &[1], &[1, 2], &[1, 1, 2]];
    check_moments(&two, &axes, bindings, |[n, m]| {
        grid([0..=n, 0..=6, 0..=7], |[i, j, k]| 3 * j <= i + m && 5 * k <= 2 * i + 7)
    })?;
    let three: Set =
        "[N]->{T[i,j,k,l]:0<=i<=N and 0<=3*j<=i and 0<=5*k<=i+1 and 0<=7*l<=2*i}".parse()?;
    let bindings = [-1, 0, 2, 9, 15].map(|n| [("N", n)]);
    check_moments(&three, &[&[], &[1], &[1, 2, 3]], bindings, |[n]| {
        grid([0..=n, 0..=5, 0..=3, 0..=4], |[i, j, k, l]| {
            3 * j <= i && 5 * k <= i + 1 && 7 * l <= 2 * i
        })
    })
}

#[test]
fn floor_maxima_preserve_small_negative_slopes() -> Result<()> {
    for d in [17_i128, 1009, 1_000_003, 1_000_000_007] {
        let limit = 1_000_000_000_000_i128;
        let top = limit + d - 1;
        let q = top / (2 * d);
        let expected = [q, q + 1].map(|r| r * (top - d * r)).into_iter().max().unwrap();
        for n in ["N", "(-N)"] {
            let source = format!("[N]->{{T[i,j]:0<=i<{n} and 0<=j and {d}*j<{limit}-{n}}}");
            check_maxima([(&source, &[], Ok(expected))])?;
        }
    }
    check_maxima([("[N]->{T[N,10000-N]: N%101=37 and N!=4986}", &[0, 1], Ok(5087 * 4913))])
}

#[test]
fn large_coupled_maxima_use_faces_and_integer_stationary_points() -> Result<()> {
    let shifted = "[M,N]->{T[M-7,-1000003*(M-7)+N+4];U[N+4,-1000003*(N+4)];V[1,53]}";
    check_maxima([
        ("[M,N]->{T[i,j]:0<=i<M and 0<=j<N and 2*M+3*N<=12000001}", &[], Ok(6_000_000_999_999)),
        (
            "[M,N,K]->{T[i,j,k]:0<=i<M and 0<=j<N and 0<=k<K and M+N+K<=3000001}",
            &[],
            Ok(1_000_001_000_000_000_000),
        ),
        (
            "[N]->{T[i,j]:0<=j<=i<N<=1000000000000 and j%1000003=0}",
            &[],
            Ok(499_999_000_004_499_991),
        ),
        ("[M,N]->{T[M,-M+11]; U[N,-N-79]}", &[0, 1], Ok(1590)),
        ("[M,N]->{T[M,-1000003*M+1];U[N,-1000003*N-1]}", &[0, 1], Ok(0)),
        ("[M,N]->{T[M,-1000003*M+N];U[N,-1000003*N]}", &[0, 1], Ok(0)),
        (shifted, &[0, 1], Ok(53)),
    ])
}

#[test]
fn nested_dense_counts_are_monotone_only_inside_their_parameter_guard() -> Result<()> {
    let triangle = "[N]->{T[i,j]:0<=i and 0<=j and 1000003*i+618031*j<=";
    check_maxima([
        (&format!("{triangle}N<=1000000000000}}"), &[], Ok(809_019_788_683)),
        (&format!("{triangle}-N<=1000000000000}}"), &[], Ok(809_019_788_683)),
        (&format!("{triangle}N}}"), &[], Err(Error::Unbounded)),
        ("[N]->{T[i]:0<=i<=N and i<=42}", &[], Ok(43)),
        ("[N]->{T[i]:-N<=i<0 and N<=1000000}", &[0], Ok(0)),
    ])
}

#[test]
fn coupled_congruences_keep_symbolic_divisibility_guards() -> Result<()> {
    let set: Set = "[N]->{T[i,j]:0<=i<N and 0<=j<N and (2*i+3*j)%3000009=0}".parse()?;
    let p = set.cardinality()?;
    let q = set.moment(&[1])?;
    let n = 3_000_009_000_i64;
    assert_eq!(p.evaluate(&parameter(n))?, (1000 * n).into());
    assert_eq!(q.evaluate(&parameter(n))?, (500 * i128::from(n) * i128::from(n - 1)).into());
    assert_eq!(set.count(&parameter(n))?, (1000 * n).into());
    Ok(())
}

#[test]
fn disjoint_residues_and_their_complement_partition_a_large_square() -> Result<()> {
    let d = 1_000_003_i64;
    let n = 1000 * d;
    let guard = "T[i,j]:0<=i<N and 0<=j<N and";
    let residues = (0..64).map(|k| format!("(2*i+3*j-{k})%{d}"));
    let pieces = residues.clone().map(|r| format!("{guard} {r}=0")).collect::<Vec<_>>();
    let holes = residues.map(|r| format!("{r}!=0")).collect::<Vec<_>>();
    let included: Set = format!("[N]->{{ {} }}", pieces.join("; ")).parse()?;
    let remaining = format!("{guard} {}", holes.join(" and "));
    let excluded: Set = format!("[N]->{{ {remaining} }}").parse()?;
    let restored: Set = format!("[N]->{{ {remaining}; {} }}", pieces[1]).parse()?;
    let hits = 64 * 1000 * n;
    // On the small square 2*i+3*j never exceeds 63 and cannot equal 1.
    for (set, expected, small) in
        [(included, hits, 169), (excluded, n * n - hits, 0), (restored, n * n - hits + 1000 * n, 0)]
    {
        let count = with_budget(4096, || set.cardinality())?.unwrap();
        assert_eq!(count.evaluate(&parameter(n))?, expected.into());
        assert_eq!(count.evaluate(&parameter(13))?, small.into());
        assert_eq!(count.evaluate(&parameter(-1))?, 0.into());
    }
    Ok(())
}

#[test]
fn equivalent_exclusions_subtract_each_point_once() -> Result<()> {
    let domain: Set = "[N]->{T[i]:-10<=i<=N and i%7!=2 and 0!=(i+5)%7
        and i%7!=7 and i%7!=-1 and i!=3 and i!=4}"
        .parse()?;
    let count = with_budget(128, || domain.cardinality())?.unwrap();
    let sum = with_budget(128, || domain.moment(&[0]))?.unwrap();
    for n in -11..=20_i64 {
        let kept = (-10..=n).filter(|i| i.rem_euclid(7) != 2 && ![3, 4].contains(i));
        let size = kept.clone().count();
        assert_eq!(with_budget(128, || domain.count(&parameter(n)))?, Some(size.into()));
        assert_eq!(count.evaluate(&parameter(n))?, size.into());
        assert_eq!(sum.evaluate(&parameter(n))?, kept.sum::<i64>().into());
    }
    Ok(())
}

#[test]
fn summing_unit_axes_preserves_signed_moments_in_any_tuple_order() -> Result<()> {
    let d = 1_000_003_i64;
    for (tuple, axis) in [("x,y,z", 2), ("x,z,y", 1), ("z,x,y", 0)] {
        let domain: Set =
            format!("[N]->{{T[{tuple}]: x>=0 and y>=0 and z<=0 and x+y-{d}*z<=N}}").parse()?;
        let count = domain.cardinality()?;
        let moment = domain.moment(&[axis])?;
        for n in [-1, 0, d - 1, d, d + 1, 3 * d + 2] {
            let mut total = 0;
            let mut sum = 0;
            for k in 0..=n.div_euclid(d) {
                let m = n - d * k;
                let layer = (m + 1) * (m + 2) / 2;
                total += layer;
                sum -= k * layer;
            }
            assert_eq!(count.evaluate(&parameter(n))?, total.into());
            assert_eq!(moment.evaluate(&parameter(n))?, sum.into());
        }
    }
    Ok(())
}

#[test]
fn coupled_periods_support_signed_and_mixed_moments() -> Result<()> {
    let (ax, ay, az) = (1_000_003_i64, 1_000_033_i64, 1_000_037_i64);
    let domain: Set =
        format!("[N]->{{ T[x,y,z]: x>=0 and y<=0 and z>=0 and {ax}*x-{ay}*y+{az}*z<=N }}")
            .parse()?;
    for axes in [&[0][..], &[1], &[2], &[0, 1], &[1, 1, 2]] {
        let moment = domain.moment(axes)?;
        for n in [-1, 0, ax, ay, 2 * ax + 7, 5 * ay + 11, 100 * ay] {
            let mut expected = 0_i128;
            for x in 0..=n.div_euclid(ax) {
                for y in 0..=(n - ax * x) / ay {
                    let m = i128::from((n - ax * x - ay * y) / az);
                    let weight =
                        axes.iter().map(|&i| [x, -y, 1][i]).map(i128::from).product::<i128>();
                    let layer = if axes.contains(&2) { m * (m + 1) / 2 } else { m + 1 };
                    expected += weight * layer;
                }
            }
            assert_eq!(moment.evaluate(&parameter(n))?, expected.into(), "{axes:?} {n}");
        }
    }
    Ok(())
}

#[test]
fn mixed_moment_of_two_independent_floors_sharing_an_axis() -> Result<()> {
    let set: Set = "[N]->{T[t,x,y]:0<=t<=N and 0<=1000003*x<=t and 0<=1000033*y<=t}".parse()?;
    let both = set.moment(&[1, 2])?;
    let n = 17_000_271_i64;
    // A pair (x,y) contributes for every t above both thresholds.
    let expected: i64 = (1..=n / 1_000_003)
        .flat_map(|x| {
            (1..=n / 1_000_033).map(move |y| x * y * (n + 1 - (1_000_003 * x).max(1_000_033 * y)))
        })
        .sum();
    assert_eq!(both.evaluate(&parameter(n))?, expected.into());
    Ok(())
}

#[test]
fn coefficients_that_need_many_slices_match_enumeration() -> Result<()> {
    for c in [6_i64, 7, 8, 10] {
        let set = format!(
            "[N]->{{A[x,y,z]:x>=0 and y>=0 and z>=0 and 2*x+3*y+{c}*z<=N and x+{c}*y+2*z<=2*N}}"
        )
        .parse()?;
        check_moments(&set, &[&[], &[0, 2]], [-1, 0, 1, 7, 20, 41].map(|n| [("N", n)]), |[n]| {
            grid([0..=n / 2, 0..=n / 3, 0..=n / c], |[x, y, z]| {
                2 * x + 3 * y + c * z <= n && x + c * y + 2 * z <= 2 * n
            })
        })?;
    }
    Ok(())
}

#[test]
fn a_shared_residue_keeps_one_polynomial_per_class() -> Result<()> {
    let set = "[N]->{T[x,y,z]:-4<=x<=4 and -4<=y<=4 and -4<=z<N
        and exists(e:0<=e<=1 and (x+2*y+z+e+N)%3=0)}"
        .parse()?;
    check_moments(&set, &[&[], &[0, 2]], (-6..=12).map(|n| [("N", n)]), |[n]| {
        grid([-4..=4, -4..=4, -4..=n - 1], |[x, y, z]| {
            (0..=1).any(|e| (x + 2 * y + z + e + n).rem_euclid(3) == 0)
        })
    })
}

#[test]
fn long_ranges_have_exact_polynomial_maxima() -> Result<()> {
    check_maxima([
        ("[N]->{T[i,j,k]:0<=i<N and 0<=j<N and 0<=k<3000-2*N}", &[], Ok(1_000_000_000)),
        (
            "[N]->{T[i,j,k]:0<=i<N and 0<=j<N and 0<=k<3000000000-2*N}",
            &[],
            Ok(1_000_000_000_000_000_000_000_000_000),
        ),
    ])
}

#[test]
fn maxima_of_polynomials_with_several_peaks_match_enumeration() -> Result<()> {
    for guard in ["N>=0", "N>=0 and N%7=3", "N>=130 and N%11=5"] {
        let set = format!("[N]->{{T[N-100,2*N-610,i]:0<=i<500-N and {guard}}}");
        let allowed = |n: i64| match guard {
            "N>=0" => true,
            "N>=0 and N%7=3" => n % 7 == 3,
            _ => n >= 130 && n % 11 == 5,
        };
        for axes in [&[0_usize, 1][..], &[1], &[0, 0, 1], &[0, 1, 1, 1]] {
            let value = |n: i64| -> i128 {
                let point = [n - 100, 2 * n - 610].map(i128::from);
                axes.iter().map(|&i| point[i]).product::<i128>() * i128::from(500 - n)
            };
            let best = (0..500).filter(|&n| allowed(n)).map(value).max().unwrap();
            check_maxima([(&set, axes, Ok(best.max(0)))])?;
        }
    }
    Ok(())
}

#[test]
fn mixed_cubic_maxima_enumerate_only_short_ranges() -> Result<()> {
    let set = |bound: i64| {
        let guard = format!("0<=M and 0<=N and M+N<={bound}");
        format!("[M,N]->{{A[M,N]:{guard}; B[M,1]:{guard}}}")
    };
    let best = grid([0..=12, 0..=12], |[m, n]| m + n <= 12)
        .iter()
        .map(|[m, n]| i128::from(m.pow(3) * (n.pow(3) + 1)))
        .max()
        .unwrap();
    let unsupported = Err(Error::Unsupported("multivariate polynomial growth"));
    check_maxima([
        (&set(12), &[0, 0, 0, 1, 1, 1], Ok(best)),
        (&set(1_000_000_000), &[0, 0, 0, 1, 1, 1], unsupported),
    ])
}

#[test]
fn nested_fibers_of_several_spaces_peak_at_one_endpoint() -> Result<()> {
    let guard = "0<=i and 0<=j and N<=1000000000";
    let count = card(&format!(
        "[N]->{{A[i,j]:{guard} and 1000003*i+618031*j<=N; B[i,j]:{guard} and 100003*i+61813*j<=N;
            C[i,j]:{guard} and i<=7 and j<=N}}"
    ))?;
    let last = count.evaluate(&parameter(1_000_000_000))?;
    assert_eq!(with_budget(4096, || count.maximum())?, Some(last));
    Ok(())
}
