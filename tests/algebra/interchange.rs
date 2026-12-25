use super::{form, names, plain, points, rebuild, same};
use icosa::algebra::Dim::{Input, Local, Output, Param};
use icosa::{
    Error, Int, Name, Point, Relation, Result, Set, Space, Values,
    algebra::{BasicPiece, LinearForm, MatrixLimits, SpaceError, Test, Wrapped},
    optimization::RationalSet,
};

fn rebind(set: &Set, shape: &Space, order: &[Name]) -> Result<Set> {
    set.clone().rebind(shape.clone(), order)
}

fn rebind_ends(map: &Relation, [from, to]: [&Space; 2], order: &[Name]) -> Result<Relation> {
    map.clone().rebind((from.clone(), to.clone()), order)
}

#[test]
fn named_spaces_union_by_key_and_preserve_empty_declarations() -> Result<()> {
    let at = |x| plain(vec![(form(x, &[(Input(0), -1)]), Test::Equal)]);
    let (a, b, scalar) = (Space::tuple("A", 1)?, Space::tuple("B", 3)?, Space::tuple("", 0)?);
    let set = Set::from_basic_spaces(
        &names(["M", "N"]),
        [
            (&a, vec![at(4)]),
            (&b, vec![]),
            (&a, vec![at(-7)]),
            (&scalar, vec![BasicPiece::default()]),
            (&Space::PARAMETERS, vec![]),
        ],
    )?;
    let copy = rebuild(&set)?;
    assert_eq!(copy.parameters(), names(["M", "N"]));
    assert_eq!(
        copy.basic_views().map(|(s, p)| (s, p.len())).collect::<Vec<_>>(),
        [(&Space::PARAMETERS, 0), (&scalar, 1), (&a, 2), (&b, 0)]
    );
    same(&copy, "{ A[4]; A[-7]; [] }")
}

#[test]
fn floor_definitions_are_ordered_and_use_mathematical_floor() -> Result<()> {
    let piece = BasicPiece {
        locals: vec![
            Some((form(0, &[(Input(0), 1), (Param(1), 1)]), 3.into())),
            Some((form(-1, &[(Local(0), 1)]), 2.into())),
        ],
        constraints: vec![
            (form(0, &[(Output(0), 1), (Local(1), -1)]), Test::Equal),
            (form(9, &[(Input(0), 1)]), Test::Nonnegative),
            (form(9, &[(Input(0), -1)]), Test::Nonnegative),
        ],
    };
    let ab = (Space::tuple("A", 1)?, Space::tuple("B", 1)?);
    let bz = (Space::tuple("B", 1)?, Space::tuple("Z", 0)?);
    let rel =
        Relation::from_basic_spaces(&names(["unused", "N"]), [(&ab, vec![piece]), (&bz, vec![])])?;
    let mut spaces = rel.basic_views();
    let (key, mut pieces) = spaces.next().unwrap();
    assert_eq!(key, &ab);
    let piece = pieces.next().unwrap().into_piece();
    assert_eq!(piece.locals.len(), 2);
    assert!(piece.locals.iter().all(Option::is_some));
    assert_eq!(spaces.next().unwrap().1.len(), 0);
    let copy = rebuild(&rel)?;
    assert_eq!(copy.parameters(), names(["N", "unused"]));
    for n in -4i32..=4 {
        let expected: Vec<_> = (-9i32..=9)
            .map(|i| {
                let j = ((i + n).div_euclid(3) - 1).div_euclid(2);
                (Point::new("A", [i]), Point::new("B", [j]))
            })
            .collect();
        assert_eq!(copy.pairs(&Values::from([("N".into(), n.into())]), 200)?, expected);
    }
    Ok(())
}

#[test]
fn local_definitions_keep_residual_tests_and_existential_witnesses() -> Result<()> {
    // 2*q = x forces a floor and also rules out odd x. The other
    // witness can take several values, of which just one need work.
    let piece = BasicPiece {
        locals: vec![None, None],
        constraints: vec![
            (form(0, &[(Input(0), 1), (Local(0), -2)]), Test::Equal),
            (form(0, &[(Local(1), 1)]), Test::Nonnegative),
            (form(5, &[(Local(1), -1)]), Test::Nonnegative),
            (form(0, &[(Local(0), 1), (Local(1), -1)]), Test::Divisible(8.into(), true)),
            (form(0, &[(Input(0), 1)]), Test::Unequal),
            (form(0, &[(Input(0), 1)]), Test::Divisible(3.into(), false)),
        ],
    };
    let set = points(1, [piece])?;
    let row = set.basic_views().next().unwrap().1.next().unwrap();
    assert!(row.locals().iter().any(Option::is_none));
    assert!(row.locals().iter().any(Option::is_some));
    let copy = rebuild(&set)?;
    for i in -20i32..=20 {
        let included = i % 2 == 0 && i % 3 != 0 && (i / 2).rem_euclid(8) <= 5;
        assert_eq!(!copy.fix(0, i)?.is_empty()?, included, "x = {i}");
    }
    Ok(())
}

#[test]
fn sparse_terms_add_exactly_and_survive_algebra() -> Result<()> {
    let big = Int::from(1) << 201usize;
    let terms = vec![(Output(0), 1.into()), (Input(0), big.clone()), (Output(0), (-2).into())];
    let piece = plain(vec![(LinearForm { constant: -&big, terms }, Test::Equal)]);
    let key = (Space::tuple("A", 1)?, Space::tuple("B", 1)?);
    let rel = Relation::from_basic_spaces(&[], [(&key, [piece])])?;
    let copy = rebuild(&rel.reverse())?;
    same(&copy, &format!("{{ B[j] -> A[i] : j = {big}*i - {big} }}"))
}

#[test]
fn parsed_constraints_and_projections_round_trip() -> Result<()> {
    let map: Relation =
        "[N] -> { A[i] -> B[j] : j = floor((i-N)/5) and i != 1; A[2] -> B[7]; [] -> C[0] }"
            .parse()?;
    assert!(rebuild(&map)?.is_equal(&map)?);
    let even = "{ A[i,j] : i = 2*j }".parse::<Set>()?.project(1)?;
    assert!(rebuild(&even)?.is_equal(&even)?);
    Ok(())
}

#[test]
fn bad_columns_parameters_and_divisors_fail_before_normalization() {
    let test = |form, test| points(1, [plain(vec![(form, test)])]);
    let floor = |form, divisor: i32| {
        let locals = vec![Some((form, divisor.into()))];
        points(1, [BasicPiece { locals, constraints: vec![] }])
    };
    for dim in [Input(1), Output(0), Param(0), Local(0)] {
        let unknown = test(form(0, &[(dim, 0)]), Test::Equal);
        assert!(matches!(unknown, Err(Error::Invalid(_))), "{dim:?}");
    }
    for d in [0, -1] {
        assert!(floor(form(0, &[]), d).is_err());
        assert!(test(form(0, &[]), Test::Divisible(d.into(), true)).is_err());
    }
    assert!(floor(form(0, &[(Local(0), 1)]), 2).is_err());
    let a = Space::tuple("A", 1).unwrap();
    assert!(Set::from_basic_spaces(&names(["N", "N"]), [(&a, [BasicPiece::default()])]).is_err());
}

#[test]
fn wrapped_spaces_round_trip_and_preserve_the_leaf_order() -> Result<()> {
    let inner = Space::pair("", Space::tuple("", 0)?, Space::tuple("B", 2)?)?;
    let shape = Space::pair("Trace", Space::tuple("A", 1)?, inner)?;
    assert_eq!(shape.arity(), 3);
    let piece = plain(vec![(form(1, &[(Input(0), 1), (Input(2), -1)]), Test::Equal)]);
    let set = Set::from_basic_spaces(&[], [(&shape, [piece])])?;
    same(&set, "{ Trace[A[i] -> [[] -> B[j,i+1]]] }")?;
    let map = set.identity()?.range_product(&set.identity()?)?;
    let copy = rebuild(&map)?;
    assert!(copy.is_equal(&map)?);
    let ((left, right), _) = copy.basic_views().next().unwrap();
    assert_eq!(left, &shape);
    assert_eq!(right, &Space::pair("", shape.clone(), shape.clone())?);
    assert!(Space::pair("", Space::PARAMETERS, shape).is_err());
    Ok(())
}

#[test]
fn borrowed_constraints_match_owned_integer_rows() -> Result<()> {
    let set: Set = "[N]->{ A[i,j]:j=floor((i+N)/7) and j%3!=1; A[i,42]:i<=N }".parse()?;
    let mut seen = 0;
    for (_, views) in set.basic_views() {
        for view in views {
            let constraints = view
                .constraints()
                .map(|(test, c, terms)| {
                    let terms = terms.map(|(d, k)| (d, k.clone())).collect();
                    (LinearForm { constant: c.clone(), terms }, test.clone())
                })
                .collect();
            let piece = BasicPiece { locals: view.locals().to_vec(), constraints };
            assert_eq!(view.into_piece(), piece);
            seen += 1;
        }
    }
    assert_eq!(seen, set.piece_count());
    Ok(())
}

#[test]
fn wide_parameter_lookups_follow_name_order() -> Result<()> {
    for n in [31, 32, 33] {
        let names: Vec<_> = (0..n).rev().map(|i| format!("________parameter_{i:02}")).collect();
        let params = names.join(",");
        let sum = names.join(" + ");
        let map: Relation =
            format!("[{params}] -> {{ A[i] -> B[j] : j >= {sum}; Z[] -> Z[] : false }}").parse()?;
        let mut sorted: Vec<Name> = names.iter().map(|n| n.as_str().into()).collect();
        sorted.sort();
        assert_eq!(map.parameters(), sorted);
        let mut spaces = map.basic_views();
        let piece = spaces.next().unwrap().1.next().unwrap().into_piece();
        let terms = &piece.constraints[0].0.terms;
        assert_eq!(terms[0], (Output(0), 1.into()));
        assert!(terms[1..].iter().map(|(d, _)| *d).eq((0..n).map(Param)));
        assert_eq!(spaces.next().unwrap().1.len(), 0);
        let parsed: Relation = map.to_string().parse()?;
        assert_eq!(parsed.parameters(), sorted);
        let copy = parsed.basic_views().next().unwrap().1.next().unwrap().into_piece();
        assert_eq!(copy, piece);
    }
    Ok(())
}

#[test]
fn wide_parameter_lookups_keep_diagnostics() {
    for n in [31, 32, 33] {
        let names: Vec<_> = (0..n).rev().map(|i| format!("________parameter_{i:02}")).collect();
        let params = names.join(",");
        for (text, message) in [
            (format!("[{params},{}] -> {{ }}", names[0]), "duplicate parameter"),
            (format!("[{params}] -> {{ [] : missing > 0 }}"), "unknown variable missing"),
        ] {
            assert!(matches!(text.parse::<Set>(), Err(Error::Invalid(s)) if s.contains(message)));
        }
    }
}

#[test]
fn wide_local_columns_distinguish_witness_and_matrix_order() -> Result<()> {
    // Only the last local has a definition, so it becomes the first witness.
    let terms: Vec<_> = (0..32).map(|i| (Local(i), 1)).collect();
    let piece = BasicPiece {
        locals: vec![None; 33],
        constraints: vec![
            (form(0, &[(Input(0), 1), (Local(32), -2)]), Test::Equal),
            (form(0, &terms), Test::Nonnegative),
        ],
    };
    let set = points(1, [piece])?;
    let view = set.basic_views().next().unwrap().1.next().unwrap();
    assert_eq!(view.locals()[0], Some((form(0, &[(Input(0), 1)]), 2.into())));
    let (_, _, row) = view.constraints().find(|(t, _, _)| **t == Test::Nonnegative).unwrap();
    assert!(row.map(|(d, _)| d).eq((1..=32).map(Local)));

    let limits = MatrixLimits { max_pieces: 1, max_cells: 70 };
    let matrices = set.sparse_constraint_matrices(limits)?;
    let matrix = &matrices[0].1[0];
    assert!(matrix.equations().next().unwrap().contains(&(34, (-2).into())));
    let ones: Vec<_> = (2..34).map(|column| (column, Int::from(1))).collect();
    assert_eq!(matrix.inequalities().next().unwrap(), ones);
    Ok(())
}

#[test]
fn rebind_restores_labels_wrapping_and_parameter_order_without_projection() -> Result<()> {
    let set: Set = "[N,K]->{ [i,j]: j=floor((i+N)/5); [K,7] }".parse()?;
    let pair = Space::pair("Pair", Space::tuple("A", 1)?, Space::tuple("B", 1)?)?;
    let order = names(["K", "unused", "N"]);
    let named = rebind(&set, &pair, &order)?;
    assert_eq!(named.parameters(), names(["K", "N", "unused"]));
    same(&named, "[K,N]->{Pair[A[i]->B[j]]:j=floor((i+N)/5);Pair[A[K]->B[7]]}")?;
    assert_eq!(named.piece_count(), set.piece_count());
    assert_eq!(set.parameters(), names(["K", "N"]));
    let bare = Space::tuple("", 2)?;
    assert!(rebind(&named, &bare, &order)?.is_equal(&set)?);
    let inner = Space::pair("", Space::tuple("X", 1)?, Space::tuple("Y", 1)?)?;
    let nested = rebind(&named, &Space::pair("Pair", Space::tuple("Tag", 0)?, inner)?, &order)?;
    let expected = "[K,N]->{Pair[Tag[]->[X[i]->Y[j]]]:j=floor((i+N)/5);Pair[Tag[]->[X[K]->Y[7]]]}";
    same(&nested, expected)?;

    let text = "[N,K]->{[i,j]->[i+K]:j%5=N; [0,0]->[N]}";
    let rebound = rebind_ends(&text.parse()?, [&pair, &Space::tuple("C", 1)?], &order)?;
    assert_eq!(rebound.parameters(), names(["K", "N", "unused"]));
    same(&rebound, "[K,N]->{Pair[A[i]->B[j]]->C[i+K]:j%5=N; Pair[A[0]->B[0]]->C[N]}")?;
    same(&rebind_ends(&rebound, [&bare, &Space::tuple("", 1)?], &order)?, text)?;
    let next = rebound.then(&"{C[x]->D[x+1]}".parse()?)?;
    same(&next, "[K,N]->{Pair[A[i]->B[j]]->D[i+K+1]:j%5=N; Pair[A[0]->B[0]]->D[N+1]}")
}

#[test]
fn rebind_keeps_the_declaration_of_empty_spaces() -> Result<()> {
    let (x, y) = (Space::tuple("X", 1)?, Space::tuple("Y", 0)?);
    let order = names(["unused", "N"]);
    let set: Set = "[N]->{ A[x]:false }".parse()?;
    let empty = rebind(&set, &x, &order)?;
    assert_eq!(empty.spaces().collect::<Vec<_>>(), [&x]);
    assert_eq!(empty.parameters(), names(["N", "unused"]));
    assert_eq!((empty.piece_count(), empty.is_empty()?), (0, true));
    assert!(rebind(&set.union(&empty), &x, &order).is_err());

    let map: Relation = "[N]->{ A[i]->B[]:false }".parse()?;
    let empty = rebind_ends(&map, [&x, &y], &order)?;
    assert_eq!(empty.basic_views().next().unwrap().0, &(x.clone(), y.clone()));
    assert_eq!(empty.parameters(), names(["N", "unused"]));
    assert_eq!(empty.piece_count(), 0);
    assert!(rebind_ends(&map.union(&empty), [&x, &y], &order).is_err());
    Ok(())
}

#[test]
fn rebind_rejects_invalid_shapes_and_parameters() -> Result<()> {
    let x = Space::tuple("X", 1)?;
    let order = names(["N"]);
    for guard in ["true", "false"] {
        let set: Set = format!("[N]->{{ A[i]:{guard} }}").parse()?;
        for bad in [&names([])[..], &names(["K"]), &names(["N", "N"])] {
            assert!(rebind(&set, &x, bad).is_err(), "{guard} {bad:?}");
        }
        assert!(rebind(&set, &Space::tuple("", 0)?, &order).is_err());
        assert!(rebind(&set, &Space::PARAMETERS, &order).is_err());
        assert!(rebind(&set.union(&"{ B[i]:false }".parse()?), &x, &order).is_err());
    }
    assert!(rebind(&Set::default(), &x, &[]).is_err());
    Ok(())
}

#[test]
fn rebind_checks_each_endpoint_independently() -> Result<()> {
    let (x, y) = (Space::tuple("X", 1)?, Space::tuple("Y", 0)?);
    let order = names(["N"]);
    let map: Relation = "[N]->{ A[i]->B[]:false }".parse()?;
    for bad in [names(["K"]).as_slice(), &names(["N", "N"])] {
        assert!(rebind_ends(&map, [&x, &y], bad).is_err(), "{bad:?}");
    }
    assert!(rebind_ends(&map, [&y, &x], &order).is_err());
    assert!(rebind_ends(&map, [&x, &Space::PARAMETERS], &order).is_err());
    assert!(rebind_ends(&Relation::default(), [&y, &y], &[]).is_err());
    Ok(())
}

#[test]
fn parameter_context_and_scalar_tuple_have_distinct_round_trips() -> Result<()> {
    for text in [
        "[N] -> { : N >= 1; [] : N <= 0; A[] : false }",
        "[N] -> { : true; [] : false }",
        "[N] -> { : false; [] }",
    ] {
        let set: Set = text.parse()?;
        let parsed: Set = rebuild(&set)?.to_string().parse()?;
        assert!(parsed.spaces().eq(set.spaces()));
        assert_eq!(parsed.parameters(), set.parameters());
        assert!(parsed.is_equal(&set)?);
    }
    Ok(())
}

#[test]
fn parameter_keys_are_only_valid_for_sets() -> Result<()> {
    let scalar = Space::tuple("", 0)?;
    let set: Set = "[N] -> { : N = 2 }".parse()?;
    assert!(rebind(&set, &Space::PARAMETERS, &names(["N"]))?.is_equal(&set)?);
    assert_ne!(Space::PARAMETERS, scalar);
    assert_eq!(Space::PARAMETERS.arity(), 0);
    assert!(Space::pair("", scalar.clone(), Space::PARAMETERS).is_err());
    assert_eq!(Space::pair("", Space::PARAMETERS, scalar), Err(SpaceError::ParameterInPair));
    Ok(())
}

#[test]
fn relation_endpoints_exclude_parameter_contexts() -> Result<()> {
    let context = Space::PARAMETERS;
    let scalar = Space::tuple("", 0)?;
    let relation: Relation = "{ [] -> [] }".parse()?;
    for key in [(context.clone(), scalar.clone()), (scalar.clone(), context.clone())] {
        assert!(Relation::from_basic_spaces(&[], [(&key, [])]).is_err());
    }
    assert!(rebind_ends(&relation, [&context, &scalar], &[]).is_err());
    assert!(rebind_ends(&relation, [&scalar, &context], &[]).is_err());
    assert!(rebind_ends(&relation, [&scalar, &scalar], &[])?.is_equal(&relation)?);
    Ok(())
}

fn nested_tuple(n: usize) -> String {
    format!("{}A[]{}", "[".repeat(n), " -> []]".repeat(n))
}

fn nested_space(n: usize) -> Result<Space> {
    Ok((0..n).try_fold(Space::tuple("A", 0)?, |s, _| Space::pair("", s, Space::tuple("", 0)?))?)
}

#[test]
fn tuple_depth_limit_applies_to_text_and_new_wrappers() -> Result<()> {
    let key = nested_tuple(128);
    let shape = nested_space(128)?;
    let set: Set = format!("{{ {key} }}").parse()?;
    assert_eq!(set.spaces().next(), Some(&shape));
    let rat: RationalSet = format!("{{ rat: {key} }}").parse()?;
    assert!(rat.integer_points().is_equal(&set)?);
    let relation: Relation = format!("{{ [] -> {key} : false }}").parse()?;
    let restored: Relation = rebuild(&relation)?.to_string().parse()?;
    let (pair, pieces) = restored.basic_views().next().unwrap();
    assert_eq!(pair, &(Space::tuple("", 0)?, shape));
    assert_eq!(pieces.len(), 0);
    assert!(Wrapped::new(&relation).is_err());
    assert!(relation.range_product(&relation).is_err());
    Ok(())
}

#[test]
fn excessive_tuple_depth_is_rejected_by_all_readers() -> Result<()> {
    let too_deep = nested_tuple(129);
    assert_eq!(Space::pair("", nested_space(128)?, Space::tuple("", 0)?), Err(SpaceError::Depth));
    assert!(format!("{{ {too_deep} }}").parse::<Set>().is_err());
    assert!(format!("{{ [] -> {too_deep} }}").parse::<Relation>().is_err());
    assert!(format!("{{ rat: {too_deep} }}").parse::<RationalSet>().is_err());
    Ok(())
}

#[test]
fn oversized_arity_is_rejected_before_materializing_coordinates() {
    assert!(Space::tuple("A", usize::MAX).is_err());
    let widest = Space::tuple("A", usize::from(u16::MAX)).unwrap();
    assert!(Space::pair("", widest.clone(), Space::tuple("", 0).unwrap()).is_ok());
    assert!(Space::pair("", widest, Space::tuple("", 1).unwrap()).is_err());
}

#[test]
fn malformed_recursive_syntax_fails_with_a_parse_error() {
    let brackets = "[".repeat(4096);
    let groups = "(".repeat(4096);
    for text in [
        format!("{{ {brackets}"),
        format!("{{ [0] : {groups}true"),
        format!("{{ [{groups}0 : true"),
        format!("{{ [0] : {}", "not ".repeat(4096)),
        format!("{{ [0] : {}", "true implies ".repeat(4096)),
        format!("{{ [{}x", "2*".repeat(4096)),
    ] {
        assert!(matches!(text.parse::<Set>(), Err(Error::Invalid(_))));
    }
    let rat = format!("{{ rat: [] : {groups}true");
    assert!(matches!(rat.parse::<RationalSet>(), Err(Error::Invalid(_))));
}
