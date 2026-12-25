mod coordinates;
mod coverage;
mod definitions;
mod demand;
mod dynamic;
mod interchange;
mod lattice;
mod matrices;
mod ownership;
mod quasipolynomial;
mod resources;
mod scope;
#[path = "../support/mod.rs"]
mod support;
mod text;

use icosa::{
    Error, Int, Name, Point, Relation, Request, Result, Set, Space, Values,
    algebra::{BasicPiece, BasicView, Dim, Key, LinearForm, Test, Union},
    runtime::Work,
};
use support::{same, stops};

fn form(constant: i32, terms: &[(Dim, i32)]) -> LinearForm {
    LinearForm {
        constant: constant.into(),
        terms: terms.iter().map(|&(d, k)| (d, k.into())).collect(),
    }
}

/// A conjunction without local variables.
fn plain(constraints: Vec<(LinearForm, Test)>) -> BasicPiece {
    BasicPiece { locals: vec![], constraints }
}

/// One tuple space A with `arity` coordinates and the given pieces.
fn points(arity: usize, pieces: impl IntoIterator<Item = BasicPiece>) -> Result<Set> {
    Set::from_basic_spaces(&[], [(&Space::tuple("A", arity)?, pieces)])
}

/// Export every basic piece and import it again.
fn rebuild<K: Key>(union: &Union<K>) -> Result<Union<K>> {
    let spaces = union.basic_views().map(|(k, v)| (k, v.map(BasicView::into_piece)));
    Union::from_basic_spaces(union.parameters(), spaces)
}

fn names<const N: usize>(names: [&str; N]) -> [Name; N] {
    names.map(Name::from)
}

#[test]
fn projection_preserves_integer_holes() -> Result<()> {
    let evens = "{ P[x,2*x] : -5 <= x <= 5 }".parse::<Set>()?.project(0)?;
    same(&evens, "{ P[y] : -10 <= y <= 10 and y % 2 = 0 }")?;
    let all: Set = "{ P[i] : -10 <= i <= 10 }".parse()?;
    let odds = all.difference(&evens)?;
    assert_eq!(odds.points(&Values::new(), 10)?.len(), 10);
    assert!(odds.intersection(&evens)?.is_empty()?);
    assert!(odds.union(&evens).is_equal(&all)?);
    Ok(())
}

#[test]
fn inverse_reads_keep_the_mask() -> Result<()> {
    let read: Relation = "{ C[t] -> P[t % 3] : 0 <= t < 8 }".parse()?;
    let selected: Relation = "{ A[] -> P[1] }".parse()?;
    let inverse = selected.then(&read.reverse())?;
    let readers = inverse.range()?.points(&Values::new(), 3)?;
    assert_eq!(readers, [1, 4, 7].map(|i| Point::new("C", [i])));
    same(&inverse.first()?, "{ A[] -> C[1] }")?;
    same(&inverse.last()?, "{ A[] -> C[7] }")
}

#[test]
fn zero_dimensional_projection_keeps_parameter_guard() -> Result<()> {
    let set: Set = "[N] -> { A[x] : 0 <= x < N }".parse()?;
    let projected = set.project(0)?;
    same(&projected, "[N] -> { A[] : N >= 1 }")?;
    assert_eq!(projected.points(&Values::from([("N".into(), 0.into())]), 1)?.len(), 0);
    assert!(matches!(set.points(&Values::new(), 2), Err(Error::Missing(_))));
    Ok(())
}

#[test]
fn nested_floors_keep_both_divisors() -> Result<()> {
    let set: Set = "{ A[x, floor((2*floor(x/2) + 2*floor(x/3))/5)] : -20 <= x <= 20 }".parse()?;
    let expected: Vec<_> = (-20i32..=20)
        .map(|x| Point::new("A", [x, (2 * x.div_euclid(2) + 2 * x.div_euclid(3)).div_euclid(5)]))
        .collect();
    assert_eq!(set.points(&Values::new(), 41)?, expected);
    Ok(())
}

#[test]
fn disjuncts_share_floor_and_remainder_only_where_used() -> Result<()> {
    let set: Set = "{ A[i,j] : -12<=i<=12 and -3<=j<=3 and
        ((i%5 <= 2 and j <= floor(i/5) and 5*floor(i/5) < i)
        or (j >= floor((i+1)/7) and (1+i)%7 = 4)
        or (i=0 and j=2)) }"
        .parse()?;
    let expected: Vec<_> = (-12i32..=12)
        .flat_map(|i| (-3..=3).map(move |j| (i, j)))
        .filter(|&(i, j)| {
            ((1..=2).contains(&i.rem_euclid(5)) && j <= i.div_euclid(5))
                || (j >= (i + 1).div_euclid(7) && (i + 1).rem_euclid(7) == 4)
                || (i == 0 && j == 2)
        })
        .map(|(i, j)| Point::new("A", [i, j]))
        .collect();
    assert_eq!(set.points(&Values::new(), 200)?, expected);
    assert!(set.basic_views().flat_map(|(_, pieces)| pieces).all(|p| p.locals().len() <= 1));
    Ok(())
}

#[test]
fn unrelated_quotients_do_not_consume_the_import_budget() -> Result<()> {
    let guard = (0..32)
        .map(|j| format!("(j = {j} and 0 <= i <= 31 and (i+{j})%32 = 0)"))
        .collect::<Vec<_>>()
        .join(" or ");
    let text = format!("{{ A[i] -> B[j] : {guard} }}");
    let map = Request::new(Some(128), None).run(|| text.parse::<Relation>())?;
    let expected = (0..32)
        .map(|i| (Point::new("A", [i]), Point::new("B", [(32 - i) % 32])))
        .collect::<Vec<_>>();
    assert_eq!(map.pairs(&Values::new(), 32)?, expected);
    Ok(())
}

#[test]
fn floor_bindings_end_with_their_existential_or_tuple() -> Result<()> {
    let set: Set = "{ A[i] : -10<=i<=10 and floor(i/3) <= 1 and
        (exists (t : t=i+1 and floor(t/2)=floor(i/3))
         or exists (t : t=i-1 and floor(t/2)=1));
        B[i] : floor(i/3) = -1 }"
        .parse()?;
    let mut expected: Vec<_> = (-10i32..=5)
        .filter(|&i| (i + 1).div_euclid(2) == i.div_euclid(3) || (i - 1).div_euclid(2) == 1)
        .map(|i| Point::new("A", [i]))
        .collect();
    expected.extend((-3..=-1).map(|i| Point::new("B", [i])));
    assert_eq!(set.points(&Values::new(), 30)?, expected);
    Ok(())
}

#[test]
fn arbitrary_precision_and_limits() -> Result<()> {
    let big = Int::from(1) << 180usize;
    let s: Set = format!("{{ P[{big}] }}").parse()?;
    assert_eq!(s.sample()?.unwrap().0, Point::new("P", [big]));
    let unbounded: Set = "{ P[i] : i>=3 }".parse()?;
    assert_eq!(unbounded.points(&Values::new(), 10), Err(Error::Unbounded));
    let large: Set = "{ P[i] : 0<=i<1000000 }".parse()?;
    assert!(matches!(large.points(&Values::new(), 100), Err(Error::Limit(_))));
    for bad in ["{ P[i*i] }", "{ P[i % 0] }", "{ P[i] : i = }", "{ P[i] } extra"] {
        assert!(bad.parse::<Set>().is_err());
    }
    Ok(())
}

#[test]
fn masked_slice_changes_the_anchor_without_moving_the_prefix() -> Result<()> {
    let read: Relation = "{ B[0] -> F[0,t] : 2<=t<=5 }".parse()?;
    let reader = "{ B[0] }".parse()?;
    let shift: Relation = "{ F[m,t] -> F[m+2,t] }".parse()?;
    for (mask, first) in [("", 2), (" and t!=2", 3)] {
        let domain = format!("{{ F[m,t] : 0<=m<4 and 0<=t<6{mask} }}").parse()?;
        let read = read.restrict(&reader, &domain)?;
        let partner = read.first()?.then(&shift)?.restrict(&reader, &domain)?;
        same(&partner, &format!("{{ B[0] -> F[2,{first}] }}"))?;
        same(&read.last()?, "{ B[0] -> F[0,5] }")?;
        assert!(partner.then(&shift)?.restrict(&reader, &domain)?.is_empty()?);
    }
    Ok(())
}

#[test]
fn projected_membership_matches_direct_integer_search() -> Result<()> {
    for a in -3i32..=3 {
        for b in 1..=4 {
            let set: Set = format!(
                "{{ X[i,j] : -5<=i<=5 and -6<=j<=6 and {a}*i+{b}*j>=3 and i!=j and (i-2*j)%3=1 }}"
            )
            .parse()?;
            let projected = set.project(0)?;
            let expected: Vec<_> = (-6i32..=6)
                .filter(|&j| {
                    (-5..=5)
                        .any(|i| a * i + b * j >= 3 && i != j && (i - 2 * j).rem_euclid(3i32) == 1)
                })
                .map(|j| Point::new("X", [j]))
                .collect();
            assert_eq!(projected.points(&Values::new(), 13)?, expected);
        }
    }
    Ok(())
}

#[test]
fn printed_isl_aliases_and_parameter_context() -> Result<()> {
    let domain: Set = "[N] -> { A[i] : 0<=i<N }".parse()?;
    let context = "[N] -> { [] : N = 6 }".parse()?;
    let domain = domain.assuming(&context)?;
    let pairs: Relation = "[N] -> { A[i] -> A[i' = 2i] : i' > 0 }".parse()?;
    let scoped = pairs.restrict(&domain, &domain)?;
    same(&scoped, "[N] -> { A[1] -> A[2] : N=6; A[2] -> A[4] : N=6 }")
}

#[test]
fn scaled_equalities_must_hold_at_the_same_point_as_the_bounds() -> Result<()> {
    for (offset, empty) in [(0, true), (3, false), (6, false), (12, true)] {
        let set: Set =
            format!("{{ [x,y] : -3 <= x <= -1 and 0 <= y <= 1 and y = 3*x + {offset} }}")
                .parse()?;
        assert_eq!(set.is_empty()?, empty);
    }
    Ok(())
}

#[test]
fn repeated_minima_bind_only_parameters_that_occur() -> Result<()> {
    let set: Set = "[M,N] -> { A[i]: M<=i<=N; B[-3] }".parse()?;
    assert_eq!(set.bind(&Values::new())?, set);
    assert_eq!(set.lex_min(&Values::new()), Err(Error::Missing("M".into())));
    for m in [-4, 9, 1] {
        let params = Values::from([("M".into(), m.into()), ("N".into(), 2.into())]);
        let mut expected = vec![Point::new("B", [-3])];
        if m <= 2 {
            expected.insert(0, Point::new("A", [m]));
        }
        assert_eq!(set.lex_min(&params)?, expected);
    }
    Ok(())
}

#[test]
fn binding_tuple_names_preserves_aliases_parameters_and_scope() -> Result<()> {
    let map: Relation = "[N] -> { A[i,i,N] -> B[j=i,i+1,N] : 0<=i<=2 and j<N;
                                   A[i+1,i,N] -> B[i,i,i] : i = -1 }"
        .parse()?;
    assert_eq!(
        map.pairs(&Values::from([("N".into(), 2.into())]), 4)?,
        [
            (Point::new("A", [0, -1, 2]), Point::new("B", [-1, -1, -1])),
            (Point::new("A", [0, 0, 2]), Point::new("B", [0, 1, 2])),
            (Point::new("A", [1, 1, 2]), Point::new("B", [1, 2, 2])),
        ]
    );
    same(&map, &map.to_string())?;
    assert!("{ A[i] : exists (i : i=1) }".parse::<Set>().is_err());
    assert!("{ A[i]; B[j] : i=j }".parse::<Set>().is_err());
    Ok(())
}

#[test]
fn imports_charge_text_before_parsing() {
    let text = format!("{{ A[{}] }}", "i".repeat(256));
    let short = stops(3, || text.parse::<Set>());
    assert_eq!((short.total(), short.count(Work::Parse)), (3, 3));
    assert_eq!(short.count(Work::Expansion), 0);
}

#[test]
fn imports_charge_guard_products_before_distributing() -> Result<()> {
    let axis = |x| (0..16).map(|i| format!("{x}={i}")).collect::<Vec<_>>().join(" or ");
    let text = format!("{{ A[i,j] : ({}) and ({}) }}", axis("i"), axis("j"));
    let bytes = text.len().div_ceil(64);
    let partial = stops(bytes + 2, || text.parse::<Set>());
    assert_eq!(partial.count(Work::Expansion), 2);
    assert_eq!(partial.total(), bytes + 2);
    let full = Request::default();
    let set = full.run(|| text.parse::<Set>())?;
    assert_eq!(set.piece_count(), 256);
    assert_eq!(full.count(Work::Parse), bytes);
    assert!(full.count(Work::Expansion) >= 16);
    let exact = Request::new(Some(full.total()), None);
    assert_eq!(exact.run(|| text.parse::<Set>())?.to_string(), set.to_string());
    Ok(())
}

#[test]
fn weak_list_order_charges_the_equal_prefix() {
    let axis = (0..10).map(|i| format!("x{i}")).collect::<Vec<_>>().join(",");
    let text = format!("{{ T[{axis}] : {axis} <<= 0,0,0,0,0,0,0,0,0,0 and false }}");
    // 55 strict tests plus 10 equalities cross the second 32-test block.
    let short = stops(text.len().div_ceil(64) + 1, || text.parse::<Set>());
    assert_eq!(short.count(Work::Expansion), 1);
    let full = Request::default();
    assert_eq!(full.run(|| text.parse::<Set>()).unwrap().piece_count(), 0);
    assert_eq!(full.count(Work::Expansion), 2);
}

#[test]
fn a_hull_bounds_each_output_axis_and_knows_when_it_is_exact() -> Result<()> {
    let window: Relation = "{ A[i] -> B[j] : 0 <= i < 4 and i <= j <= i + 2 }".parse()?;
    let hull = window.hull()?;
    assert!(hull.exact());
    let at = |f: &icosa::algebra::Piecewise, i: i64| -> Result<Option<Point>> {
        f.evaluate(&Point::new("A", vec![Int::from(i)]), &Values::new())
    };
    assert_eq!(at(&hull.lower()[0], 3)?.map(|p| p.coordinates), Some(vec![Int::from(3)]));
    assert_eq!(at(&hull.upper()[0], 3)?.map(|p| p.coordinates), Some(vec![Int::from(5)]));
    let triangle: Relation =
        "{ A[i] -> B[j, k] : 0 <= i < 4 and 0 <= j and 0 <= k and j + k <= i }".parse()?;
    let hull = triangle.hull()?;
    assert_eq!((hull.lower().len(), hull.upper().len()), (2, 2));
    assert!(!hull.exact(), "the box holds j = k = i, which the triangle does not");
    let shared: Relation = "{ A[i] -> B[i] : 0 <= i < 4; A[i] -> C[i+1] : 3 <= i < 6 }".parse()?;
    assert!(matches!(shared.hull(), Err(Error::Invalid(_))));
    Ok(())
}

#[test]
fn spaces_that_merge_leave_no_copies() -> Result<()> {
    let both: Set = "{ A[i] : 0 <= i < 3; B[i] : 0 <= i < 3; C[i] : i = 7 }".parse()?;
    let merged = both.rename("B".into(), "A".into())?;
    assert_eq!(merged.piece_count(), 2);
    assert_eq!(merged.union(&Set::default()), merged);
    same(&merged, "{ A[i] : 0 <= i < 3; C[7] }")
}

#[test]
fn subtracting_an_identity_from_a_shift_leaves_no_empty_piece() -> Result<()> {
    let shift: Relation =
        "{ A[i, j] -> A[k, l] : 0 <= i < 4 and 0 <= j < 3 and k - i = 0 and l = j + 1 }".parse()?;
    let identity: Relation = "{ A[i, j] -> A[k, l] : i - k = 0 and j - l = 0 }".parse()?;
    let rest = shift.difference(&identity)?;
    assert!(rest.is_equal(&shift)?);
    assert_eq!(rest.piece_count(), shift.piece_count());
    let fixed: Relation =
        "{ A[i, j] -> A[k, l] : 0 <= i < 4 and j = 0 and l = 0 and k = i }".parse()?;
    let moved: Relation = "{ A[i, j] -> A[k, l] : l - j != 0 }".parse()?;
    assert_eq!(fixed.intersection(&moved)?.piece_count(), 0);
    Ok(())
}

#[test]
fn extending_a_relation_adds_only_pairs_it_does_not_hold() -> Result<()> {
    let mut total: Relation = "{ A[i] -> B[j] : 0 <= i < 8 and j = i + 1 }".parse()?;
    let inside: Relation = "{ A[i] -> B[j] : 2 <= i < 5 and j = i + 1 }".parse()?;
    let fresh = total.try_extend(&inside, 1_000)?.expect("budget");
    assert_eq!((fresh.piece_count(), total.piece_count()), (0, 1));
    let next = "{ A[i] -> B[j] : 8 <= i < 12 and j = i + 1 }";
    same(&total.try_extend(&next.parse()?, 1_000)?.expect("budget"), next)?;
    let whole = "{ A[i] -> B[j] : 0 <= i < 12 and j = i + 1 }";
    same(&total, whole)?;
    assert_eq!(total.piece_count(), 1);
    assert!(total.try_extend(&whole.parse()?, 1)?.is_none());
    same(&total, whole)
}

#[test]
fn coalescing_keeps_the_pairs_and_drops_contained_pieces() -> Result<()> {
    let mut seed = 7_u64;
    let mut next = |n: u64| {
        seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
        (seed >> 33) % n
    };
    for _ in 0..40 {
        let mut union = Relation::default();
        for _ in 0..12 {
            let (low, width, shift) = (next(6), next(5), i64::try_from(next(3)).unwrap() - 1);
            let extra = ["", " and j != 2", " and i >= 1", " and j - i != 1"]
                [usize::try_from(next(4)).unwrap()];
            let guard = format!("{low} <= i <= {} and j - i = {shift}{extra}", low + width);
            // The same piece with one more constraint lies inside it.
            for guard in [&guard, &format!("{guard} and i <= 3")] {
                union = union.union(&format!("{{ A[i] -> A[j] : {guard} }}").parse()?);
            }
        }
        let coalesced = union.coalesce();
        assert!(coalesced.is_equal(&union)?);
        assert!(coalesced.piece_count() <= 12, "{} of 24", coalesced.piece_count());
    }
    Ok(())
}

#[test]
fn parser_locals_end_at_their_scope() -> Result<()> {
    let pieces: Set = "[N] -> { A[i] : exists (j : i = 2*j and exists (k : j = 3*k));
                                 B[j] : exists (i = floor(j/2) : i = N) }"
        .parse()?;
    assert_eq!(pieces.parameters(), names(["N"]));
    same(&pieces, "[N] -> { A[i] : i % 6 = 0; B[j] : 2*N <= j <= 2*N+1 }")?;
    let rational: icosa::optimization::RationalSet =
        "{ rat: A[x, x+1] : 2*x=4; rat: B[x] : 3*x=9 }".parse()?;
    same(&rational.integer_points(), "{ A[2,3]; B[3] }")
}
