use super::same;
use icosa::{Error, Point, Relation, Result, Values};

#[test]
fn an_unbounded_fiber_differs_from_an_absent_input() -> Result<()> {
    for src in [
        "{A[i]->B[0]:i<0; A[i]->B[j]:i>=0}",
        "{A[i]->B[j]; A[i]->C[0]}",
        "[N]->{A[i]->B[j]: i=N and N<0; A[i]->B[0]: N>=0}",
    ] {
        let map: Relation = src.parse()?;
        assert!(matches!(map.lex_min(), Err(Error::Unbounded)));
        assert!(matches!(map.lex_max(), Err(Error::Unbounded)));
    }
    let map: Relation = "{A[i]->B[j]:j>=i and i>0; A[i]->C[k]:k>=0 and i<0}".parse()?;
    let min = map.lex_min()?;
    let evaluate = |i: i32| min.evaluate(&Point::new("A", [i]), &Values::new());
    assert_eq!(evaluate(-1)?, Some(Point::new("C", [0])));
    assert_eq!(evaluate(0)?, None);
    assert_eq!(evaluate(1)?, Some(Point::new("B", [1])));
    Ok(())
}

#[test]
fn later_pieces_and_large_floors_preserve_symbolic_minima() -> Result<()> {
    let map: Relation = "{A[i]->B[0,j]:j>=0; A[i]->B[1,j]}".parse()?;
    same(map.lex_min()?.graph(), "{A[i]->B[0,0]}")?;
    assert!(matches!(map.lex_max(), Err(Error::Unbounded)));
    let map: Relation = "{A[i]->B[j]:j>=floor(i/1000003)}".parse()?;
    let min = map.lex_min()?;
    for i in [-1_000_004_i32, -1, 0, 1_000_002, 1_000_003] {
        let first = min.evaluate(&Point::new("A", [i]), &Values::new())?;
        assert_eq!(first, Some(Point::new("B", [i.div_euclid(1_000_003)])));
    }
    Ok(())
}

#[test]
fn wrapping_preserves_the_space_behind_an_identical_coordinate() -> Result<()> {
    let map: Relation = "{A[0]->B[0]; C[0]->B[0]; A[]->B[0,0]}".parse()?;
    let wrapped = icosa::algebra::Wrapped::new(&map)?;
    assert!(wrapped.unwrap(wrapped.set())?.is_equal(&map)?);
    assert_eq!(wrapped.set().points(&Values::new(), 3)?.len(), 3);
    let pairs = map.wrap()?;
    assert_eq!(pairs.count(&Values::new())?, 3.into());
    assert!(pairs.unwrap()?.is_equal(&map)?);
    let outside = "{ [C[1] -> B[1]] }".parse()?;
    assert!(wrapped.unwrap(&outside).is_err());
    assert!(map.domain()?.unwrap().is_err());
    Ok(())
}

#[test]
fn wide_residue_classes_keep_their_first_and_last_point() -> Result<()> {
    let map: Relation = "{A[i]->B[j]: j>=0 and j%1000003=1}".parse()?;
    same(map.lex_min()?.graph(), "{A[i]->B[1]}")?;
    let map: Relation = "{A[i]->B[j]: j<=0 and j%1000003=1}".parse()?;
    same(map.lex_max()?.graph(), "{A[i]->B[-1000002]}")
}
