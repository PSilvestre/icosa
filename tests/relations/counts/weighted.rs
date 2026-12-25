use super::{
    Error, Int, PiecewisePolynomial, Relation, Result, Set, Values, parameter, with_budget,
};
use crate::{at, same, stops};
use icosa::{Name, Request};

fn weighted(domain: &str, weights: &str) -> Result<PiecewisePolynomial> {
    domain.parse::<Set>()?.weighted(&weights.parse()?)
}

#[test]
fn short_final_tiles_sum_to_the_extent() -> Result<()> {
    let weights = "[N] -> { T[t] -> [4] : 4*t + 4 <= N; T[t] -> [N - 4*t] : 4*t + 4 > N }";
    let sizes = weighted("[N] -> { T[t] : 0 <= 4*t < N }", weights)?;
    for n in -3_i64..=21 {
        assert_eq!(sizes.evaluate(&parameter(n))?, n.max(0).into(), "N={n}");
    }
    let bounded = weighted("[N] -> { T[t] : 0 <= 4*t < N <= 1000 }", weights)?;
    assert_eq!(bounded.evaluate(&parameter(1001))?, Int::from(0));
    assert_eq!(bounded.maximum()?, 1000.into());
    Ok(())
}

fn holes(n: i64) -> i64 {
    if n > 100 {
        return 0;
    }
    (0..n).filter(|&i| i != 3 && i % 5 != 4).map(|i| 10 - i).sum()
}

#[test]
fn signed_weights_skip_holes_and_keep_the_zero_region() -> Result<()> {
    let domain = "[N] -> { T[i] : 0 <= i < N <= 100 and i != 3 and i % 5 != 4 }";
    let sum = weighted(domain, "{ T[i] -> [10 - i] }")?;
    for n in -3_i64..=105 {
        assert_eq!(sum.evaluate(&parameter(n))?, holes(n).into(), "N={n}");
    }
    let best = (0..=100).map(holes).max().unwrap();
    assert_eq!(sum.maximum()?, best.into());
    Ok(())
}

#[test]
fn weights_agree_with_counts_moments_and_floors() -> Result<()> {
    let triangle: Set = "[N] -> { T[i,j] : 0 <= j <= i < N }".parse()?;
    let sum = |weights: &str| -> Result<_> { triangle.weighted(&weights.parse()?) };
    let ones = sum("{ T[i,j] -> [1] }")?;
    let columns = sum("{ T[i,j] -> [j] }")?;
    let floors = sum("{ T[i,j] -> [floor(i/2) - j] }")?;
    let count = triangle.cardinality()?;
    let moment = triangle.moment(&[1])?;
    for n in -2_i64..=12 {
        let p = parameter(n);
        assert_eq!(ones.evaluate(&p)?, count.evaluate(&p)?, "N={n}");
        assert_eq!(columns.evaluate(&p)?, moment.evaluate(&p)?, "N={n}");
        let expected: i64 = (0..n).flat_map(|i| (0..=i).map(move |j| i.div_euclid(2) - j)).sum();
        assert_eq!(floors.evaluate(&p)?, expected.into(), "N={n}");
    }
    let bounded = weighted("[N] -> { T[i,j] : 0 <= j <= i < N <= 1000 }", "{ T[i,j] -> [2] }")?;
    assert_eq!(bounded.maximum()?, 1_001_000.into());
    Ok(())
}

#[test]
fn parameters_of_both_inputs_stay_symbolic() -> Result<()> {
    let domain: Set = "{ A[i] : 0 <= i < 4; B[] }".parse()?;
    let weights: Relation = "[S] -> { A[i] -> [S]; B[] -> [-1] }".parse()?;
    let sum = domain.weighted(&weights)?;
    for (guard, _) in sum.pieces() {
        assert_eq!(guard.parameters(), ["S"].map(Name::from));
    }
    for s in -3_i64..=3 {
        assert_eq!(sum.evaluate(&at([("S", s)]))?, (4 * s - 1).into());
    }
    assert_eq!(sum.maximum(), Err(Error::Unbounded));
    for (context, best) in [("[S] -> { : S <= 10 }", 39), ("[S] -> { : S <= -1 }", 0)] {
        let sum = domain.assuming(&context.parse()?)?.weighted(&weights)?;
        assert_eq!(sum.maximum()?, best.into(), "{context}");
    }
    Ok(())
}

#[test]
fn spaces_share_one_disjoint_partition() -> Result<()> {
    let domain = "[N] -> { A[i] : 0 <= i < N; B[i] : 2 <= i <= N + 1 }";
    let sum = weighted(domain, "{ A[i] -> [i]; B[i] -> [-1] }")?;
    for n in -4_i64..=9 {
        let p = parameter(n);
        let mut active = 0;
        for (guard, _) in sum.pieces() {
            active += guard.points(&p, 1)?.len();
        }
        assert!(active <= 1, "N={n}");
        let expected: i64 = (0..n).sum::<i64>() - n.max(0);
        assert_eq!(sum.evaluate(&p)?, expected.into(), "N={n}");
    }
    Ok(())
}

#[test]
fn overlaps_count_once_and_extra_weights_are_ignored() -> Result<()> {
    let domain: Set = "{ A[i] : 0 <= i <= 5; A[i] : 3 <= i <= 8; C[j] : 0 = 1 }".parse()?;
    // Overlapping weight pieces agree. B lies outside the domain and is not a function.
    let weights = "{ A[i] -> [i] : i <= 4; A[i] -> [i] : i >= 2; B[] -> [n] : 0 <= n <= 1 }";
    let sum = domain.weighted(&weights.parse()?)?;
    assert_eq!(sum.evaluate(&Values::new())?, 36.into());
    assert_eq!(sum.maximum()?, 36.into());
    let empty = Set::default().weighted(&Relation::default())?;
    assert_eq!(empty.pieces().len(), 0);
    assert_eq!(empty.maximum()?, 0.into());
    Ok(())
}

#[test]
fn malformed_weights_are_invalid() {
    for (domain, weights) in [
        ("{ A[i] : 0 <= i < 4 }", "{ A[i] -> B[i] }"),
        ("{ A[i] : 0 <= i < 4 }", "{ A[i] -> [i, 1] }"),
        ("{ A[i] : 0 <= i < 4 }", "{ A[i] -> [1] : i < 3 }"),
        ("{ A[i] : 0 <= i < 4; B[] }", "{ A[i] -> [1] }"),
        ("{ A[i] : 0 <= i < 4 }", "{ A[i] -> [n] : 0 <= n <= 1 }"),
        ("[N] -> { A[0] }", "[N] -> { A[i] -> [0]; A[i] -> [1] : N > 5 }"),
    ] {
        assert!(matches!(weighted(domain, weights), Err(Error::Invalid(_))), "{weights}");
    }
}

// Weighted counts of 0 <= stride*i <= top give floors of the cut c.
// The first five share c; the last two also share N.
type Floor = (&'static str, i64, &'static str, [i64; 3], i64);
const FLOORS: [Floor; 7] = [
    ("A", 3, "c", [0, 1, 0], 32),
    ("B", 3, "c + 1", [0, 1, 1], -64),
    ("C", 3, "c + 2", [0, 1, 2], 32),
    ("D", 2, "c", [0, 1, 0], -16),
    ("E", 2, "c + 1", [0, 1, 1], 16),
    ("F", 2, "N", [1, 0, 0], 8),
    ("G", 2, "N + c", [1, 1, 0], -8),
];
const SCOPE: i64 = 6;

fn floor_sum(floors: &[Floor], n: i64, c: i64) -> i64 {
    let weigh = |&(_, stride, _, [per_n, per_c, offset], weight): &Floor| {
        let top = per_n * n + per_c * c + offset;
        let count = if top < 0 { 0 } else { top / stride + 1 };
        weight * count
    };
    floors.iter().map(weigh).sum()
}

fn floor_weights(floors: &[Floor], cap: i64) -> Result<PiecewisePolynomial> {
    let scope = format!("-{SCOPE} <= c <= 3*N - 4 and N <= {cap}");
    let mut domain = Vec::new();
    let mut weights = Vec::new();
    for (name, stride, top, _, weight) in floors {
        domain.push(format!("{name}[i] : 0 <= {stride}*i <= {top} and {scope}"));
        weights.push(format!("{name}[i] -> [{weight}]"));
    }
    let domain = format!("[N, c] -> {{ {} }}", domain.join("; "));
    weighted(&domain, &format!("{{ {} }}", weights.join("; ")))
}

// Compare every cut, including negative ones, and the certified peak.
fn check_floors(floors: &[Floor]) -> Result<()> {
    let sum = floor_weights(floors, SCOPE)?;
    let mut best = 0;
    for n in -1..=SCOPE + 1 {
        for c in -SCOPE - 3..=3 * SCOPE {
            let inside = -SCOPE <= c && c <= 3 * n - 4 && n <= SCOPE;
            let expected = if inside { floor_sum(floors, n, c) } else { 0 };
            assert_eq!(sum.evaluate(&at([("N", n), ("c", c)]))?, expected.into(), "{n} {c}");
            best = best.max(expected);
        }
    }
    assert_eq!(sum.maximum()?, best.into(), "{}", floors.len());
    Ok(())
}

#[test]
fn coupled_cut_floors_peak_by_residue() -> Result<()> {
    check_floors(&FLOORS[..5])?;
    check_floors(&FLOORS)?;
    // Lifted floors relax independently over the whole range of c.
    let large = floor_weights(&FLOORS[..5], 1_000_000)?;
    let request = Request::new(Some(500_000), None);
    assert_eq!(request.run(|| large.maximum())?, 48.into());
    Ok(())
}

#[test]
fn limits_and_unbounded_domains_propagate() -> Result<()> {
    let domain: Set = "[N] -> { T[i,j] : 0 <= j <= i < N }".parse()?;
    let weights: Relation = "{ T[i,j] -> [i - j] }".parse()?;
    stops(1, || domain.weighted(&weights));
    let total = domain.weighted(&weights)?;
    assert!(with_budget(0, || total.maximum())?.is_none());
    let open = weighted("[N] -> { T[i] : i >= N }", "{ T[i] -> [1] }");
    assert!(matches!(open, Err(Error::Unbounded)));
    Ok(())
}

#[test]
fn million_period_floors_split_at_changes_instead_of_every_residue() -> Result<()> {
    let p = weighted(
        "[c]->{A[i]:-10000000<=i and 1000003i<=c;
               B[i]:-10000000<=i and 1000003i<=c+1;
               C[i]:-10000000<=i and 1000003i<=c+2}",
        "{A[i]->[1]; B[i]->[-2]; C[i]->[1]}",
    )?;
    let r = Request::new(Some(20_000), None);
    let over = r.run(|| {
        assert_eq!(p.maximum()?, Int::from(1));
        p.above(&Int::ZERO)
    })?;
    for c in
        [-2_000_008_i64, -1_000_005, -3, -2, -1, 0, 1, 1_000_000, 1_000_001, 1_000_002, 2_000_004]
    {
        let expected = i64::from(c.rem_euclid(1_000_003) == 1_000_001);
        assert_eq!(over.count(&at([("c", c)]))?, Int::from(expected));
    }
    assert!(with_budget(0, || p.above(&Int::ZERO))?.is_none());
    Ok(())
}

#[test]
fn signed_threshold_includes_implicit_zero_and_rejects_nonlinear_pieces() -> Result<()> {
    let negative = weighted("[n]->{T[i]:0<=i<n}", "{T[i]->[-2]}")?;
    same(&negative.above(&Int::from(-4))?, "[n]->{[]:n<=1}")?;
    let count = "[n]->{T[i,j]:0<=i<n and 0<=j<n}".parse::<Set>()?.cardinality()?;
    assert!(matches!(count.above(&Int::from(10)), Err(Error::Unsupported(_))));
    Ok(())
}
