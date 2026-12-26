use super::{at, same, stops};
use icosa::{Error, Int, Point, Relation, Result, Values, algebra::Piecewise};

fn function(text: &str) -> Result<Piecewise> {
    Piecewise::try_from(text.parse::<Relation>()?)
}

#[test]
fn only_functions_have_pointwise_values() -> Result<()> {
    for text in ["{ A[i] -> B[i]; A[i] -> C[i] }", "{ [i] -> [j] : i <= j <= i+1 }"] {
        assert!(matches!(function(text), Err(Error::Invalid(_))));
    }
    let f = function("[N] -> { A[i] -> B[i] : i < 0; A[i] -> B[N] : i >= 0; D[] -> C[] }")?;
    let fast = f.prepare()?;
    for p in [Point::new("A", [-1]), Point::new("D", [] as [i32; 0]), Point::new("Z", [0])] {
        assert_eq!(fast.evaluate(&p, &Values::new()), f.evaluate(&p, &Values::new()));
    }
    let mut p = Point::new("A", [-1]);
    assert_eq!(fast.evaluate(&p, &Values::new()), Err(Error::Missing("N".to_owned())));
    p.coordinates.clear();
    assert!(matches!(fast.evaluate(&p, &Values::new()), Err(Error::Invalid(_))));
    Ok(())
}

#[test]
fn one_input_space_can_have_both_implicit_and_explicit_outputs() -> Result<()> {
    let f = function(
        "{ A[i] -> B[j] : 0 <= j <= i and j <= 2-i and (j-i)%2 = 0;
                        A[i] -> C[i+1] : i > 2 }",
    )?;
    let fast = f.prepare()?;
    for i in -1..5 {
        let p = Point::new("A", [i]);
        let expected = match i {
            0..=2 => Some(Point::new("B", [i % 2])),
            3.. => Some(Point::new("C", [i + 1])),
            _ => None,
        };
        assert_eq!(fast.evaluate(&p, &Values::new())?, expected);
        assert_eq!(f.evaluate(&p, &Values::new())?, expected);
    }
    Ok(())
}

#[test]
fn arithmetic_matches_spaces_domains_and_parameter_names() -> Result<()> {
    let f = function("[N]->{A[i]->B[i+N,floor(i/2)] : i>=-4; C[i]->B[i,0]}")?;
    let g = function("[M]->{A[i]->B[M-i,floor((i-1)/3)] : i<8; C[i]->D[i,0]}")?;
    let total = f.add(&g)?;
    assert_eq!(total.graph().parameters(), ["M", "N"].map(icosa::Name::from));
    same(&total.graph().domain()?, "{A[i]: -4<=i<8}")?;
    let result = total.sub(&g)?.scale(-3)?.prepare()?;
    let params = at([("M", 5), ("N", -2)]);
    let sum = total.prepare()?;
    for i in -7_i32..12 {
        let input = Point::new("A", [i]);
        let defined = (-4..8).contains(&i);
        let half = i.div_euclid(2);
        let expected = defined.then(|| Point::new("B", [3, half + (i - 1).div_euclid(3)]));
        assert_eq!(sum.evaluate(&input, &params)?, expected);
        assert_eq!(
            result.evaluate(&input, &params)?,
            defined.then(|| Point::new("B", [-3 * (i - 2), -3 * half]))
        );
    }
    same(total.scale(0)?.graph(), "{A[i]->B[0,0]: -4<=i<8}")?;
    Ok(())
}

#[test]
fn composition_restriction_and_lexicographic_choice() -> Result<()> {
    let f = function("{A[i]->B[i,2] : i>=-2}")?;
    let g = function("{A[i]->B[0,3] : i<=2}")?;
    let lo = f.min(&g)?;
    same(lo.graph(), "{A[i]->B[i,2]: -2<=i<=0; A[i]->B[0,3]: 0<i<=2}")?;
    same(f.max(&g)?.graph(), "{A[i]->B[i,2]: 0<i<=2; A[i]->B[0,3]: -2<=i<=0}")?;
    let post = function("{B[x,y]->C[x+y]}")?;
    let restricted = lo.then(&post)?.restrict(&"{A[i]: i%2=0}".parse()?)?;
    same(restricted.graph(), "{A[-2]->C[0]; A[0]->C[2]; A[2]->C[3]}")?;
    let unit = function("{X[]->Y[]}")?;
    same(unit.min(&unit)?.graph(), "{X[]->Y[]}")?;
    let huge = Int::ONE << 160usize;
    assert_eq!(
        post.scale(huge.clone())?.prepare()?.evaluate(&Point::new("B", [4, 5]), &Values::new())?,
        Some(Point::new("C", [huge * 9]))
    );
    Ok(())
}

#[test]
fn a_prepared_scan_respects_the_request() -> Result<()> {
    let parts = (0..96).map(|i| format!("A[{i}]->B[{}]", i * i)).collect::<Vec<_>>().join(";");
    let f = function(&format!("{{{parts}}}"))?;
    stops(0, || f.prepare());
    let prepared = f.prepare()?;
    let p = Point::new("A", [-1]);
    stops(0, || prepared.evaluate(&p, &Values::new()));
    assert_eq!(prepared.evaluate(&p, &Values::new())?, None);
    Ok(())
}
