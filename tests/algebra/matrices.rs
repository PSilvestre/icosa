use super::{form, names, plain, points, stops};
use icosa::Dim::{Input, Local, Output, Param};
use icosa::{
    BasicPiece, ConstraintMatrices, Error, Int, Key, LimitReason, MatrixLimits, Name, Relation,
    Request, Result, Set, Space, Test, Union, Work,
};
use std::fmt::Debug;

const LIMITS: MatrixLimits = MatrixLimits { max_pieces: 64, max_cells: 4096 };

fn tuple(name: &str, arity: usize) -> Space {
    Space::tuple(name, arity).unwrap()
}

/// Export dense matrices, and check that the sparse export holds the same rows.
fn export<K: Key + Debug>(
    union: &Union<K>,
    limits: MatrixLimits,
) -> Result<Vec<(&K, Vec<ConstraintMatrices>)>> {
    let dense = union.constraint_matrices(limits)?;
    let sparse = union.sparse_constraint_matrices(limits)?;
    assert_eq!(dense.len(), sparse.len());
    for ((key, pieces), (other, compact)) in dense.iter().zip(&sparse) {
        assert_eq!(key, other);
        assert_eq!(pieces.len(), compact.len());
        for (d, s) in pieces.iter().zip(compact) {
            assert_eq!(
                (d.width, d.equations.len(), d.inequalities.len()),
                (s.width, s.equations().len(), s.inequalities().len())
            );
            let rows = d.equations.iter().chain(&d.inequalities);
            for (row, entries) in rows.zip(s.equations().chain(s.inequalities())) {
                let expected = row.iter().enumerate().filter(|(_, k)| **k != Int::ZERO);
                assert!(expected.eq(entries.iter().map(|(i, k)| (*i, k))));
            }
        }
    }
    Ok(dense)
}

#[test]
fn sparse_rows_omit_constants_that_vanish_during_splitting() -> Result<()> {
    let piece = plain(vec![
        (form(1, &[(Input(0), 1)]), Test::Unequal),
        (form(1, &[(Output(0), 1)]), Test::Divisible(5.into(), false)),
    ]);
    let key = (tuple("A", 1), tuple("B", 1));
    let map = Relation::from_basic_spaces(&[], [(&key, [piece])])?;
    export(&map, LIMITS)?;
    let sparse = map.sparse_constraint_matrices(LIMITS)?;
    let pieces = &sparse[0].1;
    assert_eq!(pieces.len(), 2);
    assert_eq!(pieces[0].width, 4);
    assert!(pieces[0].inequalities().any(|row| row == [(1, 1.into())]));
    for p in pieces {
        assert!(p.inequalities().any(|row| row == [(2, 1.into()), (3, (-5).into())]));
        assert!(
            p.inequalities().any(|row| row == [(0, 3.into()), (2, (-1).into()), (3, 5.into())])
        );
    }
    Ok(())
}

#[test]
fn zero_rows_and_zero_pieces_are_distinct() -> Result<()> {
    let set: Set = "[P,Q]->{ A[i,j]; B[k]: false }".parse()?;
    let spaces = export(&set, MatrixLimits { max_pieces: 1, max_cells: 0 })?;
    let free = ConstraintMatrices { width: 5, equations: vec![], inequalities: vec![] };
    assert_eq!(spaces, [(&tuple("A", 2), vec![free]), (&tuple("B", 1), vec![])]);
    let map: Relation = "{ A[x]->[B[i]->C[j]]; D[]->E[]: false }".parse()?;
    let spaces = export(&map, LIMITS)?;
    assert_eq!(spaces[0].0, map.basic_views().next().unwrap().0);
    assert_eq!(spaces[0].1[0].width, 4);
    assert_eq!(spaces[1], (&(tuple("D", 0), tuple("E", 0)), vec![]));
    Ok(())
}

#[test]
fn grouped_rows_share_one_parameter_order_and_keep_empty_pairs() -> Result<()> {
    let first: Relation = "[Z,P]->{A[i]->B[j]: i+2j>=3P+5Z+7; A[]->B[j]: false}".parse()?;
    let second: Relation = "[Q,Z]->{A[i]->B[j,k]: k+Z>=Q; A[i]->B[]: false}".parse()?;
    let empty: Relation = "[N]->{A[]->B[]: false}".parse()?;
    let union = Relation::union_all([&empty, &first, &second]);
    assert_eq!(union.parameters(), names(["N", "P", "Q", "Z"]));
    let map = union.align_params(&names(["Q", "Pad", "P", "N", "Z"]))?;
    let limits = MatrixLimits { max_pieces: 2, max_cells: 17 };
    let rows = export(&map, limits)?;
    let short = MatrixLimits { max_cells: 16, ..limits };
    assert_eq!(map.sparse_constraint_matrices(short), Err(Error::Limit(LimitReason::MatrixCells)));
    assert_eq!(rows.len(), 5);
    for &(a, b) in &[(0, 0), (0, 1), (1, 0)] {
        assert!(rows.contains(&(&(tuple("A", a), tuple("B", b)), vec![])));
    }
    for (outputs, expected) in
        [(1, vec![-7, 0, -3, 0, 0, -5, 1, 2]), (2, vec![0, 0, 0, 0, -1, 1, 0, 0, 1])]
    {
        let key = (tuple("A", 1), tuple("B", outputs));
        let (_, pieces) = rows.iter().find(|(pair, _)| **pair == key).unwrap();
        assert_eq!((pieces.len(), pieces[0].width), (1, expected.len()));
        let row: Vec<_> = expected.into_iter().map(Int::from).collect();
        assert_eq!(pieces[0].inequalities, [row]);
    }
    Ok(())
}

#[test]
fn wide_parameter_columns_follow_names_across_spaces() -> Result<()> {
    let text: Vec<_> = (0..64).map(|i| format!("p{i}")).collect();
    let names: Vec<Name> = text.iter().map(|n| n.as_str().into()).collect();
    let terms: Vec<_> = (0..64).map(Param).zip(1..=64).collect();
    let piece = plain(vec![(form(0, &terms), Test::Nonnegative)]);
    let (a, b) = (tuple("A", 0), tuple("B", 2));
    let points = Set::from_basic_spaces(&names, [(&a, [piece.clone()]), (&b, [piece])])?;
    let order: Vec<_> = names.iter().rev().copied().collect();
    let points = points.align_params(&order)?;
    let mut sorted: Vec<_> = (1..=64).zip(&names).collect();
    sorted.sort_by_key(|&(_, name)| *name);
    let expected: Vec<_> = sorted.into_iter().map(|(k, _)| Int::from(k)).collect();
    for (space, pieces) in export(&points, LIMITS)? {
        let row = &pieces[0].inequalities[0];
        assert_eq!(row.len(), 65 + space.arity());
        assert_eq!(row[1..65], expected);
    }
    Ok(())
}

#[test]
fn columns_follow_the_declaration_and_preserve_large_values() -> Result<()> {
    let big = Int::from(1) << 160usize;
    let mut f = form(-7, &[(Param(1), 3), (Input(0), 1), (Output(1), -2), (Local(0), 5)]);
    f.terms.push((Param(0), big.clone()));
    let piece = BasicPiece { locals: vec![None], constraints: vec![(f, Test::Equal)] };
    let key = (tuple("S", 1), tuple("T", 2));
    let map = Relation::from_basic_spaces(&names(["Z", "A"]), [(&key, [piece])])?;
    let map = map.align_params(&names(["A", "N", "Z"]))?;
    let m = &export(&map, LIMITS)?[0].1[0];
    assert_eq!(m.width, 8);
    assert_eq!(
        m.equations[0],
        [(-7).into(), 3.into(), 0.into(), big, 1.into(), 0.into(), (-2).into(), 5.into()]
    );
    assert_eq!(m.inequalities, Vec::<Vec<Int>>::new());
    Ok(())
}

#[test]
fn floor_bounds_are_emitted_once_and_keep_stricter_guards() -> Result<()> {
    let piece = BasicPiece {
        locals: vec![Some((form(0, &[(Input(0), 1)]), 5.into()))],
        constraints: vec![(form(0, &[(Local(0), 1)]), Test::Nonnegative)],
    };
    let set = points(1, [piece])?;
    let m = &export(&set, LIMITS)?[0].1[0];
    assert_eq!(m.width, 3);
    assert_eq!(m.inequalities.len(), 3);
    for row in [[0, 1, -5], [4, -1, 5], [0, 0, 1]] {
        assert!(m.inequalities.contains(&row.map(Int::from).to_vec()));
    }
    Ok(())
}

fn holds(m: &ConstraintMatrices, x: i32, a: i32, b: i32) -> bool {
    let value = |row: &[Int]| row.iter().zip([1, x, a, b]).map(|(k, v)| k * v).sum::<Int>();
    m.equations.iter().all(|r| value(r) == Int::ZERO)
        && m.inequalities.iter().all(|r| value(r) >= Int::ZERO)
}

#[test]
fn modular_tests_have_independent_integer_quotients() -> Result<()> {
    let f = form(0, &[(Input(0), 1)]);
    let piece = plain(vec![
        (f.clone(), Test::Divisible(2.into(), true)),
        (f, Test::Divisible(3.into(), false)),
    ]);
    let set = points(1, [piece])?;
    let m = &export(&set, LIMITS)?[0].1[0];
    assert_eq!((m.width, m.equations.len(), m.inequalities.len()), (4, 1, 2));
    for x in -12..=12 {
        let exists = (-6..=6).any(|a| (-6..=6).any(|b| holds(m, x, a, b)));
        assert_eq!(exists, x % 2 == 0 && x % 3 != 0);
    }
    Ok(())
}

#[test]
fn disequalities_split_disjointly_and_limits_span_all_spaces() -> Result<()> {
    let set: Set = "{ A[i,j]: i!=0 and j!=0; B[x]:x>=0 }".parse()?;
    let limits = MatrixLimits { max_pieces: 5, max_cells: 26 };
    let spaces = export(&set, limits)?;
    assert_eq!(spaces[0].1.len(), 4);
    for i in -1..=1 {
        for j in -1..=1 {
            let count = spaces[0].1.iter().filter(|m| holds(m, i, j, 0)).count();
            assert_eq!(count, usize::from(i != 0 && j != 0));
        }
    }
    for small in
        [MatrixLimits { max_pieces: 4, ..limits }, MatrixLimits { max_cells: 25, ..limits }]
    {
        assert!(matches!(set.constraint_matrices(small), Err(Error::Limit(_))));
        assert!(matches!(set.sparse_constraint_matrices(small), Err(Error::Limit(_))));
    }
    Ok(())
}

#[test]
fn export_rejects_width_and_split_overflow_before_allocating_rows() -> Result<()> {
    let huge = MatrixLimits { max_pieces: usize::MAX, max_cells: usize::MAX };
    let error = Space::tuple("", usize::MAX).unwrap_err();
    assert_eq!(error, icosa::SpaceError::Arity);
    assert!(matches!(Error::from(error), Error::Invalid(_)));
    let constraints = (0..128).map(|i| (form(i, &[(Input(0), 1)]), Test::Unequal)).collect();
    let set = points(1, [plain(constraints)])?;
    assert!(matches!(set.constraint_matrices(huge), Err(Error::Limit(_))));
    assert!(matches!(set.sparse_constraint_matrices(huge), Err(Error::Limit(_))));
    Ok(())
}

#[test]
fn matrix_requests_cover_splits_and_dense_width_even_for_sparse_output() -> Result<()> {
    let parameters = (0..256).map(|i| format!("p{i}")).collect::<Vec<_>>().join(",");
    let set: Set = format!("[{parameters}] -> {{ X[i] : i != 1; Y[] : false }}").parse()?;
    let full = Request::default();
    let dense = full.run(|| set.constraint_matrices(LIMITS))?;
    assert_eq!(full.count(Work::MatrixExport), 4);
    let short = stops(3, || set.sparse_constraint_matrices(LIMITS));
    assert_eq!(short.count(Work::MatrixExport), 3);
    let exact = Request::new(Some(4), None);
    assert_eq!(
        exact.run(|| set.sparse_constraint_matrices(LIMITS))?,
        set.sparse_constraint_matrices(LIMITS)?
    );
    assert_eq!(export(&set, LIMITS)?, dense);
    let cells = MatrixLimits { max_cells: 0, ..LIMITS };
    let none = Request::new(Some(0), None);
    let refused = none.run(|| set.constraint_matrices(cells));
    assert_eq!(refused, Err(Error::Limit(LimitReason::MatrixCells)));
    Ok(())
}
