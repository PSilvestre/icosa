use super::rebuild;
use super::{form, plain, same};
use icosa::algebra::Dim::{Input, Output, Param};
use icosa::{
    Affine, Error, Int, Name, Relation, Result, Set, Space, Values,
    algebra::{AxisBounds, Dim, Test},
    runtime::Limit,
};
use std::cmp::Ordering;

#[test]
fn coordinate_selection_reorders_projects_and_adds_free_axes() -> Result<()> {
    let points: Set = "[N] -> { A[i,2*i] : 0 <= i < N }".parse()?;
    assert!(matches!(points.select(&[Some(1), Some(1)]), Err(Error::Invalid(_))));
    assert!(matches!(points.select(&[Some(2)]), Err(Error::Invalid(_))));
    let selected = points.select(&[Some(1), None])?;
    same(&selected, "[N] -> { A[y,x] : 0 <= y < 2*N and y % 2 = 0 }")
}

#[test]
fn projection_and_permutation_keep_the_order_of_the_other_axes() -> Result<()> {
    let points: Set = "[N] -> { A[i,j,k] : 0 <= i < N and j = 2*i and k = j + 1 }".parse()?;
    same(&points.project(1)?, "[N] -> { A[i,2*i+1] : 0 <= i < N }")?;
    same(&points.permute(&[2, 0, 1])?, "[N] -> { A[2*i+1,i,2*i] : 0 <= i < N }")?;
    for order in [&[0, 0, 1][..], &[0, 1, 3], &[0, 1]] {
        assert!(matches!(points.permute(order), Err(Error::Invalid(_))));
    }
    // The order is checked even when there is no space to apply it to.
    assert!(matches!(Set::default().permute(&[1, 1]), Err(Error::Invalid(_))));
    Ok(())
}

#[test]
fn comparisons_and_kept_axes_match_their_definitions() -> Result<()> {
    let read: Relation = "{ A[t,i] -> B[s,j] : 0 <= t,s < 5 and i = j and 0 <= i < 3 }".parse()?;
    for (order, text) in
        [(Ordering::Less, "t < s"), (Ordering::Equal, "t = s"), (Ordering::Greater, "t > s")]
    {
        let region: Relation = format!("{{ A[t,i] -> B[s,j] : {text} }}").parse()?;
        let expected = read.intersection(&region)?;
        assert!(read.compare(&[(0, 0, order)])?.is_equal(&expected)?);
    }
    let kept = read.compare(&[(0, 0, Ordering::Less)])?.keep_axes(&[0], &[0])?;
    same(&kept, "{ A[t] -> B[s] : 0 <= t < s < 5 }")?;
    let anonymous = kept.relabel(Name::ANONYMOUS, Name::ANONYMOUS)?;
    same(&anonymous, "{ [t] -> [s] : 0 <= t < s < 5 }")
}

#[test]
fn a_relation_depends_only_on_the_axes_that_change_its_outputs() -> Result<()> {
    let read: Relation = "{ [t,i] -> [i] : 0 <= t < 4 and 0 <= i < 3 }".parse()?;
    assert!(!read.depends_on(0)?);
    assert!(read.depends_on(1)?);
    assert!(!read.same_coordinates()?);
    assert!("{ A[i] -> B[i] : i >= 0 }".parse::<Relation>()?.same_coordinates()?);
    assert!(!"{ A[i] -> B[i + 1] }".parse::<Relation>()?.same_coordinates()?);
    assert!(!"{ A[i] -> B[i, 0] }".parse::<Relation>()?.same_coordinates()?);
    Ok(())
}

#[test]
fn spaces_without_points_do_not_change_a_property_of_every_pair() -> Result<()> {
    for text in ["{ A[i] -> B[i,j] : false }", "{ A[i] -> B[i]; C[i] -> D[] : i < 0 and i > 0 }"] {
        assert!(text.parse::<Relation>()?.same_coordinates()?, "{text}");
    }
    Ok(())
}

#[test]
fn unions_list_their_declared_keys_in_order() -> Result<()> {
    let map: Relation = "{ B[i] -> C[i]; A[i] -> C[i] : false; A[i] -> B[i] }".parse()?;
    let at = |name: &str| Space::tuple(name, 1);
    let expected = [(at("A")?, at("B")?), (at("A")?, at("C")?), (at("B")?, at("C")?)];
    assert!(map.keys().eq(&expected));
    let points = map.domain()?;
    assert!(points.keys().eq(points.spaces()));
    Ok(())
}

#[test]
fn pairs_and_points_share_one_scan_limit_across_spaces() -> Result<()> {
    let rows = ["A", "B"].map(|s| format!("{s}[0] -> C[0]; {s}[1] -> C[0]; {s}[650] -> C[0]"));
    let map: Relation = format!("{{ {} }}", rows.join("; ")).parse()?;
    let values = Values::new();
    assert_eq!(map.pairs(&values, 64)?.len(), 6);
    let limit = Some(Error::Limit(Limit::Argument("scan range")));
    assert_eq!(map.wrap()?.points(&values, 6).err(), limit);
    assert_eq!(map.pairs(&values, 6).err(), limit);
    Ok(())
}

#[test]
fn a_singleton_has_one_point_for_each_parameter_value() -> Result<()> {
    assert!("[N] -> { A[i] : i = N }".parse::<Set>()?.is_singleton()?);
    assert!(!"{ A[i] : 0 <= i < 2 }".parse::<Set>()?.is_singleton()?);
    assert!(!"{ A[0]; B[0] }".parse::<Set>()?.is_singleton()?);
    Ok(())
}

#[test]
fn successors_are_the_next_inputs_with_the_same_output() -> Result<()> {
    let cells: Relation = "{ [t] -> [t % 3] : 0 <= t < 9 }".parse()?;
    same(&cells.successors()?, "{ [t] -> [t + 3] : 0 <= t < 6 }")?;
    let order = cells.lex_less_than(&"{ [s] -> [1] : 0 <= s < 2 }".parse()?)?;
    same(&order, "{ [t] -> [s] : 0 <= t < 9 and t % 3 = 0 and 0 <= s < 2 }")
}

#[test]
fn axis_ranges_join_all_parameter_values() -> Result<()> {
    let set: Set = "[N] -> { A[i] : N <= i < 2*N and N <= 4; A[9] }".parse()?;
    assert_eq!(set.axis_range(0)?, Some((Some(1.into()), Some(9.into()))));
    let empty: Set = "{ A[i] : 0 = 1 }".parse()?;
    assert_eq!(empty.axis_range(0)?, None);
    let ray: Set = "[N] -> { A[i] : 0 <= i and (N > 0 or i < 5) }".parse()?;
    assert_eq!(ray.axis_range(0)?, Some((Some(0.into()), None)));
    let [lower, upper] = AxisBounds::new(&ray, 0)?.into_graphs()?;
    assert!(lower.is_ok());
    assert!(matches!(upper, Err(Error::Unbounded)));
    Ok(())
}

/// `{ [x] -> [v] : v = 1 (mod 3) and x - width <= v <= x }`. A width of 2 holds one value, a
/// width of 1 none where `x` is a multiple of 3.
#[test]
fn a_residue_class_between_two_bounds_gives_at_most_one_value() -> Result<()> {
    let (input, output) = (Dim::Input(0), Dim::Output(0));
    let key = (Space::tuple(Name::ANONYMOUS, 1)?, Space::tuple(Name::ANONYMOUS, 1)?);
    for width in [2_i32, 1] {
        let piece = plain(vec![
            (form(-1, &[(output, 1)]), Test::Divisible(3.into(), true)),
            (form(0, &[(input, 1), (output, -1)]), Test::Nonnegative),
            (form(width, &[(input, -1), (output, 1)]), Test::Nonnegative),
        ]);
        let map = Relation::from_basic_spaces(&[], [(&key, [piece])])?;
        let groups = map.explicit_pieces()?;
        let [(_, pieces)] = groups.as_slice() else { panic!("one pair of spaces") };
        let [piece] = pieces.as_slice() else { panic!("one conjunction") };
        for x in -7..8_i32 {
            let gap = (x - 1).rem_euclid(3);
            let expected = (gap <= width).then(|| vec![Int::from(x - gap)]);
            assert_eq!(piece.evaluate(&[x.into()], &Values::new())?, expected, "{x}");
        }
    }
    Ok(())
}

#[test]
fn successors_compare_only_inputs_with_shared_outputs() -> Result<()> {
    let events: Relation = "[N] -> { A[i] -> X[i] : 0<=i<N; B[i] -> X[i-1] : 1<=i<=N;
                                     C[i] -> Y[i] : 0<=i<N }"
        .parse()?;
    let next = events.successors()?;
    assert_eq!(next.parameters(), events.parameters());
    same(&next, "[N] -> { A[i] -> B[i+1] : 0<=i<N }")?;
    let mixed: Relation = "{ A[] -> X[]; B[i] -> Y[i] }".parse()?;
    assert!(matches!(mixed.successors(), Err(Error::Invalid(_))));
    Ok(())
}

#[test]
fn axis_ranges_keep_integer_endpoints_when_projecting_other_coordinates() -> Result<()> {
    let points: Set = "{ A[i,j,k] : 2i + 3j = 17 and i >= 0 and j >= 0 }".parse()?;
    // The integer solutions for (i,j) are (1,5), (4,3) and (7,1).
    assert_eq!(points.axis_range(0)?, Some((Some(1.into()), Some(7.into()))));
    assert_eq!(points.axis_range(1)?, Some((Some(1.into()), Some(5.into()))));
    assert_eq!(points.axis_range(2)?, Some((None, None)));
    Ok(())
}

#[test]
fn parameter_terms_survive_independent_updates() -> Result<()> {
    let coefficient = |a: &Affine, name: &str| {
        a.parameters().find(|&(n, _)| n == Name::from(name)).map(|(_, k)| k.clone())
    };
    let huge = Int::from(1) << 257_usize;
    let original = Affine::parameter("x".into()) * huge.clone() + Affine::constant(9);
    let pair = original.clone() - Affine::parameter("y".into());
    assert_eq!(coefficient(&pair, "y"), Some(Int::from(-1)));

    let scaled = pair * (-&huge);
    assert_eq!(coefficient(&scaled, "x"), Some(-(&huge * &huge)));
    let rest = scaled.clone() - Affine::parameter("y".into()) * huge.clone();
    assert_eq!(rest.parameters().count(), 1);
    assert_eq!(coefficient(&scaled, "y"), Some(huge.clone()));
    assert_eq!(coefficient(&original, "x"), Some(huge.clone()));
    assert_eq!(rest.evaluate(&Values::from([("x".into(), 0.into())]))?, Int::from(-9) * &huge);
    Ok(())
}

#[test]
fn renaming_preserves_parameters_floors_and_axis_identity() -> Result<()> {
    let relation: Relation = "[N] -> { A[i,j] -> B[j,floor((i+N)/7)] : i >= -N }".parse()?;
    assert!(rebuild(&relation.reverse())?.reverse().is_equal(&relation)?);
    let shift: Relation = "[N] -> { A[i,j] -> A[i+N,j] : N > 0 }".parse()?;
    assert!(!shift.has_fixed_point()?);
    assert!(shift.then(&shift.reverse())?.has_fixed_point()?);
    Ok(())
}

#[test]
fn reversal_keeps_wrapped_axes_in_lexical_key_order() -> Result<()> {
    let map: Relation = "[N] -> { Pair[A[a,b,c] -> B[d,e,f,g,h,i,j,k]] -> C[u,v,w] :
        u + 2*w = k + 3*c + N }"
        .parse()?;
    let ((left, right), _) = map.basic_views().next().unwrap();
    let reversed = map.reverse();
    let (key, mut pieces) = reversed.basic_views().next().unwrap();
    assert_eq!(key, &(right.clone(), left.clone()));
    let piece = pieces.next().unwrap().into_piece();
    let mut terms = piece.constraints[0].0.terms.clone();
    terms.sort();
    let expected: Vec<(_, Int)> = vec![
        (Param(0), (-1).into()),
        (Input(0), 1.into()),
        (Input(2), 2.into()),
        (Output(2), (-3).into()),
        (Output(10), (-1).into()),
    ];
    let negated: Vec<_> = expected.iter().map(|(d, k)| (*d, -k)).collect();
    assert!(terms == expected || terms == negated);
    assert_eq!(reversed.reverse().to_string(), map.to_string());
    Ok(())
}
