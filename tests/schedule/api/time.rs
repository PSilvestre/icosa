use crate::pluto;
use icosa::schedule::{Clock, Step};
use icosa::{Affine, Error, Name, Point, Problem, Result, Set, Values, schedule::AffineOptions};

#[test]
fn select_negative_times_and_unbounded_parameter_ranges() -> Result<()> {
    let p: Problem = "domain=[N]->{ S[i]:0<=i<N }".parse()?;
    let schedule =
        p.check_clock(Clock { coefficients: vec![-1], order: vec![("S".into(), -3)] })?;
    let times: Set = "[K]->{[t]: -K<=t<=-4}".parse()?;
    let selected = schedule.instances_at(&times)?;
    assert!(selected.is_equal(&"[K,N]->{S[i]:1<=i<N and i<=K-3}".parse()?)?);
    let params = Values::from([("N".into(), 1_000_000.into()), ("K".into(), 5.into())]);
    let plan = schedule.plan_at(&times, &params, 2)?;
    assert_eq!(
        plan.0,
        [Step::Sequence(vec![Point::new("S", [2])]), Step::Sequence(vec![Point::new("S", [1])])]
    );
    assert!(matches!(schedule.plan_at(&times, &params, 1), Err(Error::Limit(_))));
    for invalid in ["{[x,y]}", "{X[t]}", "{[]}"] {
        assert!(schedule.instances_at(&invalid.parse()?).is_err());
    }
    Ok(())
}

#[test]
fn band_selection_preserves_inner_order_and_handles_scalars() -> Result<()> {
    let p: Problem = "domain={ S[i,j]: 0<=i<5 and 0<=j<3 }
    order={ S[i,j]->S[i,j-1]; S[i,j]->S[i+1,j] }"
        .parse()?;
    let s = pluto(&p, &AffineOptions::default())?;
    let times = "{[1];[3]}".parse()?;
    let full = s.instantiate(&Values::new(), 50)?;
    let plan = s.plan_at(&times, &Values::new(), 6)?;
    assert_eq!(plan.0, [full.plan().0[1].clone(), full.plan().0[3].clone()]);
    let p: Problem = "domain={A[]; B[]}\nedge={B[]->A[]}".parse()?;
    let s = pluto(&p, &AffineOptions::default())?;
    assert!(s.instances_at(&"{[0]}".parse()?)?.is_equal(p.domain())?);
    assert!(s.instances_at(&times)?.is_empty()?);
    Ok(())
}

#[test]
fn parameter_substitution_is_simultaneously_symbolic_and_capture_free() -> Result<()> {
    let s: Set = "[N] -> { S[i] : 0<=i<N }".parse()?;
    let (n, i) = (Name::from("N"), Name::from("i"));
    let replaced = s.substitute(n, &(Affine::parameter(n) + Affine::parameter(i)))?;
    assert!(replaced.is_equal(&"[N,i]->{S[x]:0<=x<N+i}".parse()?)?);
    Ok(())
}
