use super::same;
use icosa::{
    Error, Int, Relation, Request, Result, Set, Space,
    algebra::{Dim, Stride},
    runtime::Limit,
};

#[test]
fn hull_uses_joint_integer_points_and_preserves_spaces() -> Result<()> {
    let points: Set = "[N] -> { A[0, N] : N >= 1; A[2, N+4] : N >= 1; B[7, -1] }".parse()?;
    let hull = points.affine_hull()?;
    same(&hull, "[N] -> { A[x, N+2*x]; B[7,-1] }")?;
    assert!(points.is_subset(&hull)?);
    assert!(hull.affine_hull()?.is_equal(&hull)?);
    let empty: Set = "{ A[x,y] : 2*x + 2*y = 1 }".parse()?;
    assert!(empty.affine_hull()?.is_empty()?);
    let edges: Relation = "{ A[i] -> B[3*i-1] : i % 5 = 2 and i >= 0 }".parse()?;
    same(&edges.affine_hull()?, "{ A[i] -> B[3*i-1] }")?;
    same(&edges.wrap()?.affine_hull()?, "{ [A[i] -> B[3*i-1]] }")
}

#[test]
fn aggregate_stride_is_the_tightest_progression_even_with_holes() -> Result<()> {
    let points: Set = "{ A[-19]; A[-7]; A[11]; B[-1]; C[x] : 2*x = 1 }".parse()?;
    let strides = points.stride(0)?;
    let periodic = Stride::Periodic { step: 6.into(), offset: 5.into() };
    assert_eq!(strides[&Space::tuple("A", 1)?], periodic);
    assert_eq!(strides[&Space::tuple("B", 1)?], Stride::Fixed((-1).into()));
    assert_eq!(strides[&Space::tuple("C", 1)?], Stride::Empty);
    assert!(points.stride(1).is_err());
    assert!(points.fiber_stride(0, &[0]).is_err());
    let request = Request::new(Some(0), None);
    assert_eq!(request.run(|| points.affine_hull()), Err(Error::Limit(Limit::Work)));
    Ok(())
}

#[test]
fn relative_stride_uses_parameters_and_projected_support() -> Result<()> {
    let points: Set = "[N] -> { A[x] : (x - N) % 4 = 0 }".parse()?;
    let key = Space::tuple("A", 1)?;
    assert_eq!(points.stride(0)?[&key], Stride::Periodic { step: Int::ONE, offset: Int::ZERO });
    let stride = points.fiber_stride(0, &[])?.remove(&key).unwrap().unwrap();
    assert_eq!(stride.step, 4.into());
    assert_eq!(stride.numerator.terms.len(), 1);
    let (dim, coefficient) = &stride.numerator.terms[0];
    assert_eq!(*dim, Dim::Param(0));
    assert_eq!((coefficient - &stride.denominator) % 4, Int::ZERO);
    assert_eq!(&stride.numerator.constant % 4, Int::ZERO);
    same(&stride.support, "[N] -> { A[] }")?;

    Ok(())
}

#[test]
fn relative_stride_with_retained_axes() -> Result<()> {
    let points: Set = "{ A[x,y] : x = 2*y-2 and x >= 0 }".parse()?;
    let key = Space::tuple("A", 2)?;
    let stride = points.fiber_stride(1, &[0])?.remove(&key).unwrap().unwrap();
    assert_eq!(stride.step, Int::ZERO);
    assert_eq!(stride.numerator.terms, vec![(Dim::Input(0), Int::ONE)]);
    assert_eq!(stride.numerator.constant, 2.into());
    assert_eq!(stride.denominator, 2.into());
    same(&stride.support, "{ A[x] : x >= 0 and x % 2 = 0 }")?;
    let varying: Set = "{ A[0,0]; A[0,4]; A[1,1]; A[1,7] }".parse()?;
    let stride = varying.fiber_stride(1, &[0])?.remove(&key).unwrap().unwrap();
    assert_eq!(stride.step, 2.into());
    assert!(varying.fiber_stride(1, &[0, 0]).is_err());
    Ok(())
}
