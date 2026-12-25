use crate::pluto;
use icosa::{
    Error, Goals, Problem, Request, Result, Solver,
    runtime::{Context, Limit},
    schedule::{AffineOptions, Fusion, Kind},
};
use std::fmt::Write;

const GRID: &str = "domain={A[i,j]:0<=i<4 and 0<=j<4}
    next={A[i,j]->A[i+1,j]}
    close={A[i,j]~A[i+1,j]}";

#[test]
fn joint_solve_accepts_a_wide_model_that_fits() -> Result<()> {
    // The relative offsets alone span 510 nonnegative simplex columns.
    let mut domain = String::from("A[i]:0<=i<4");
    for i in 0..255 {
        write!(domain, "; S{i}[]").unwrap();
    }
    let p: Problem = format!("domain={{{domain}}}\norder={{S0[] -> A[i]}}").parse()?;
    let opts = AffineOptions { fusion: Fusion::Joint, ..AffineOptions::default() };
    let request = Request::default().with_workspace_limit(192 << 20);
    let schedule = request.run(|| pluto(&p, &opts))?;
    assert!(schedule.guarantees(&p.channel(Kind::Before))?);
    assert!((1..=(192 << 20)).contains(&request.peak_workspace_bytes()));
    Ok(())
}

#[test]
fn peak_is_live_across_copies_and_released_after_each_solve() -> Result<()> {
    let p: Problem = GRID.parse()?;
    let opts = AffineOptions { fusion: Fusion::Joint, ..AffineOptions::default() };
    let pool = Context::new(1)?;
    let solve = || pool.run(|| pluto(&p, &opts));
    let first = Request::default();
    let expected = first.run(solve)?.map()?;
    let peak = first.peak_workspace_bytes();
    assert!(peak > 0);
    let parallel = Context::new(if cfg!(feature = "parallel") { 2 } else { 1 })?;
    let exact = Request::default().with_workspace_limit(peak);
    exact.run(|| {
        for _ in 0..2 {
            assert!(parallel.run(|| pluto(&p, &opts))?.map()?.is_equal(&expected)?);
        }
        Ok(())
    })?;
    assert_eq!(exact.peak_workspace_bytes(), peak);

    let tight = Request::default().with_workspace_limit(peak - 1);
    let failure = tight.run(solve).err().unwrap();
    let Error::Limit(Limit::Workspace { requested, available }) = failure else {
        panic!("{failure}");
    };
    assert!(requested > available);
    assert!(tight.peak_workspace_bytes() < peak);
    assert!(std::error::Error::source(&failure).is_some());
    Ok(())
}

#[test]
fn automatic_decomposition_shares_the_work_limit() -> Result<()> {
    let p: Problem = GRID.parse()?;
    let pool = Context::new(if cfg!(feature = "parallel") { 2 } else { 1 })?;
    for goals in [Goals::new(), Goals::new().tier([("close", 1)])] {
        let options = AffineOptions { goals, ..AffineOptions::default() };
        let request = |work| Request::new(work, None).with_workspace_limit(0);
        let solve = || pool.run(|| pluto(&p, &options));
        let full = request(None);
        assert!(full.run(solve)?.guarantees(&p.channel(Kind::Before))?);
        assert_eq!(full.peak_workspace_bytes(), 0);
        request(Some(full.total())).run(solve)?;
        let short = request(Some(full.total() - 1));
        assert!(matches!(short.run(solve), Err(Error::Limit(Limit::Work))));
        let carry = request(None);
        assert!(
            carry
                .run(|| p.solve(&Solver::Feautrier(options.clone())))?
                .guarantees(&p.channel(Kind::Before))?
        );
        assert_eq!(carry.peak_workspace_bytes(), 0);
    }
    Ok(())
}

#[test]
fn interrupts_take_priority_over_workspace_fallback() -> Result<()> {
    let p: Problem = GRID.parse()?;
    let cancelled = Request::default().with_workspace_limit(0);
    let expired = Request::new(None, Some(std::time::Instant::now())).with_workspace_limit(0);
    assert!(matches!(expired.run(|| pluto(&p, &AffineOptions::default())), Err(Error::Deadline)));
    cancelled.cancel();
    assert!(matches!(
        cancelled.run(|| pluto(&p, &AffineOptions::default())),
        Err(Error::Cancelled)
    ));
    Ok(())
}
