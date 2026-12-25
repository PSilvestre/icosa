use super::{form, same};
use icosa::{
    Error, Int, Name, Point, Request, Result, Set, Values,
    algebra::{
        Dim::{Input, Param},
        QuasiFold, QuasiPolynomial as Q,
    },
    optimization::Rational,
    runtime::Limit,
};

fn integer(n: i64) -> Rational {
    Rational::from_integer(n.into())
}

#[test]
fn arithmetic_intersects_guards_and_preserves_rational_values() -> Result<()> {
    let domain: Set = "[N] -> { T[i] : -4 <= i <= N }".parse()?;
    let x = Q::floor(&domain, &form(0, &[(Input(0), 1)]), 2.into())?;
    let shifted = Q::floor(&domain, &form(1, &[(Param(0), 1)]), 1.into())?;
    let half = Q::constant(&"{ T[i] : i != 0 }".parse()?, Rational::new(1.into(), 2.into()))?;
    let f = x.mul(&half)?.add(&shifted)?;
    let params = Values::from([("N".into(), 2.into())]);
    same(f.domain(), "[N] -> { T[i] : -4 <= i <= N and i != 0 }")?;
    let eval = |q: &Q, i: i32| q.evaluate(&Point::new("T", [i]), &params);
    assert_eq!(eval(&f, -1)?, Some(Rational::new(5.into(), 2.into())));
    assert_eq!(eval(&f, -3)?, Some(integer(2)));
    assert_eq!(eval(&f, 0)?, None);
    assert_eq!(eval(&f.extend_zero(&domain)?, 0)?, Some(integer(0)));
    assert_eq!(eval(&f.extend_zero(&domain)?, 3)?, None);
    assert_eq!(eval(&f.sub(&f)?.pow(0)?, -1)?, Some(integer(1)));
    assert!(f.union(&x).is_err());
    assert!(x.extend_zero(f.domain()).is_err());
    Ok(())
}

#[test]
fn reject_unknown_parameters_and_axes() -> Result<()> {
    let domain: Set = "[N] -> { T[i] : -4 <= i <= N }".parse()?;
    let x = Q::floor(&domain, &form(0, &[(Input(0), 1)]), 2.into())?;
    assert!(x.evaluate(&Point::new("T", [0]), &Values::new()).is_err());
    assert!(x.add(&Q::constant(&"{ B[i] }".parse()?, integer(1))?).is_err());
    assert!(Q::floor(&domain, &form(0, &[(Param(1), 1)]), Int::ONE).is_err());
    assert!(Q::floor(&domain, &form(0, &[(Input(1), 1)]), Int::ONE).is_err());
    assert!(Q::floor(&domain, &form(0, &[]), Int::ZERO).is_err());
    Ok(())
}

#[test]
fn folds_keep_defined_alternatives_and_respect_scan_limits() -> Result<()> {
    let params = Values::new();
    let square =
        Q::floor(&"{ T[i] : -2 <= i <= 2 }".parse()?, &form(0, &[(Input(0), 1)]), 1.into())?
            .pow(2)?;
    let three = Q::constant(&"{ T[i] : 1 <= i <= 3 }".parse()?, integer(3))?;
    let left = square.restrict(&"{ T[i] : i < 1 }".parse()?)?;
    let joined = left.union(&three)?;
    assert_eq!(joined.maximum(&params, 6)?, Some(integer(4)));
    assert_eq!(joined.minimum(&params, 6)?, Some(integer(0)));
    let high = QuasiFold::max(&[square.clone(), three.clone()])?;
    let low = QuasiFold::min(&[square])?.combine(&QuasiFold::min(&[three])?)?;
    assert!(low.combine(&high).is_err());
    let at = |fold: &QuasiFold, i: i32| fold.evaluate(&Point::new("T", [i]), &params);
    for (i, lo, hi) in [
        (-3, None, None),
        (-2, Some(4), Some(4)),
        (0, Some(0), Some(0)),
        (1, Some(1), Some(3)),
        (2, Some(3), Some(4)),
        (3, Some(3), Some(3)),
        (4, None, None),
    ] {
        assert_eq!(at(&high, i)?, hi.map(integer));
        assert_eq!(at(&low, i)?, lo.map(integer));
    }
    let right = low.restrict(&"{ T[i] : i > 0 }".parse()?)?;
    assert_eq!(right.maximum(&params, 3)?, Some(integer(3)));
    assert_eq!(right.minimum(&params, 2), Err(Error::Limit(Limit::Argument("points"))));
    assert_eq!(at(&QuasiFold::max(&[])?, 2)?, None);
    Ok(())
}

#[test]
fn converted_counts_keep_zero_regions_and_parameter_scope() -> Result<()> {
    let source: Set = "[N] -> { T[i] : 0 <= i < N }".parse()?;
    let count = Q::from_count(&source.cardinality()?)?;
    let scalar = Point::new(Name::ANONYMOUS, Vec::<Int>::new());
    for n in -2..=5 {
        let values = Values::from([("N".into(), n.into())]);
        let actual = count.evaluate(&scalar, &values)?;
        assert_eq!(actual, Some(Rational::from_integer(source.count(&values)?)));
    }
    let values = Values::from([("N".into(), Int::from(2).pow(32_768))]);
    let tight = Request::new(Some(16), None);
    assert_eq!(tight.run(|| count.evaluate(&scalar, &values)), Err(Error::Limit(Limit::Work)));
    let empty: Set = "[N] -> { T[i] : i < 0 and i >= 0 }".parse()?;
    let zero = Q::from_count(&empty.cardinality()?)?;
    assert_eq!(zero.domain().parameters(), empty.parameters());
    Ok(())
}

#[test]
fn thirty_binomials_and_shared_powers_need_no_term_expansion() -> Result<()> {
    let vars = (0..30).map(|i| format!("x{i}")).collect::<Vec<_>>().join(",");
    let domain: Set = format!("{{ T[{vars}] }}").parse()?;
    let one = Q::constant(&domain, integer(1))?;
    let mut product = one.clone();
    for i in 0..30 {
        let x = Q::floor(&domain, &form(0, &[(Input(i), 1)]), 1.into())?;
        product = product.mul(&x.add(&one)?)?;
    }
    let result = product.add(&one)?;
    let point = Point::new("T", [1; 30]);
    let params = Values::new();
    let limited = Request::new(Some(512), None);
    assert_eq!(limited.run(|| result.evaluate(&point, &params))?, Some(integer((1 << 30) + 1)));
    let mut shared = one;
    for _ in 0..30 {
        shared = shared.add(&shared)?;
    }
    let limited = Request::new(Some(128), None);
    assert_eq!(limited.run(|| shared.evaluate(&point, &params))?, Some(integer(1 << 30)));
    let huge = shared.pow(u32::MAX)?;
    let failure = huge.evaluate(&point, &params).unwrap_err();
    assert_eq!(failure.to_string(), "work limit reached: constant size");
    Ok(())
}
