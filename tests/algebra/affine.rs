use super::rebuild;
use icosa::Dim::{Input, Output, Param};
use icosa::{Affine, Int, Name, Relation, Result, Values};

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
