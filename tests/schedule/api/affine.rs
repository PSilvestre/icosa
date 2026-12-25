use crate::pluto;
use icosa::schedule::explain::Explanation;
use icosa::{
    Error, Goals, Problem, Request, Result, Solver,
    runtime::Limit,
    schedule::{AffineOptions, Fusion, Kind},
};

const RETRY: &str = include_str!("../../data/affine_retry.poly");

#[test]
fn first_success_preserves_pluto_and_its_cost() -> Result<()> {
    let p: Problem = "domain={A[i]:0<=i<=5; B[]}\nnext={A[i]->A[i+1]}".parse()?;
    let opts = AffineOptions { goals: Goals::new().tie_break(["B", "A"]), ..Default::default() };
    let plain = Request::default();
    let expected = plain.run(|| pluto(&p, &opts))?;
    let request = Request::new(Some(plain.total()), None);
    let (result, trace) = Explanation::run(&request, || p.solve(&Solver::Auto(opts)));
    let checked = result?;
    assert_eq!(checked.rows(), expected.rows());
    assert_eq!(checked.notes(), expected.notes());
    assert!(request.counts().eq(plain.counts()));
    assert_eq!(trace.solver, Some("auto"));
    assert!(trace.attempts.iter().all(|a| a.solver == "pluto"));
    Ok(())
}

#[test]
fn retry_and_output_share_the_request() -> Result<()> {
    let p: Problem = RETRY.parse()?;
    let opts = AffineOptions { goals: Goals::new().tie_break(["B", "A"]), ..Default::default() };
    let first = Request::default();
    assert!(matches!(first.run(|| pluto(&p, &opts)), Err(Error::Stalled)));
    let output = |solver: &Solver| -> Result<_> {
        let schedule = p.solve(solver)?;
        Ok((schedule.map()?, schedule.bands()?, schedule))
    };
    let second = Request::default();
    let (map, bands, _) = second.run(|| output(&Solver::Feautrier(opts.clone())))?;
    let total = first.total() + second.total();
    let solve = || output(&Solver::Auto(opts.clone()));
    let exact = Request::new(Some(total), None);
    let (result, trace) = Explanation::run(&exact, solve);
    let actual = result?;
    assert!(actual.2.guarantees(&p.channel(Kind::Before))?);
    assert!(actual.0.is_equal(&map)?);
    assert_eq!(actual.1, bands);
    assert_eq!(exact.total(), total);
    let pluto_work =
        trace.attempts.iter().filter(|a| a.solver == "pluto").map(|a| a.work).sum::<usize>();
    assert_eq!(pluto_work, first.total());
    let short = Request::new(Some(total - 1), None);
    assert!(matches!(short.run(solve), Err(Error::Limit(Limit::Work))));
    Ok(())
}

#[test]
fn a_limit_of_the_request_and_invalid_goals_end_both_searches() -> Result<()> {
    let p: Problem = RETRY.parse()?;
    let opts = AffineOptions { fusion: Fusion::Joint, ..Default::default() };
    let auto = Solver::Auto(opts.clone());
    for req in [Request::new(Some(1), None), Request::default().with_workspace_limit(0)] {
        let (result, trace) = Explanation::run(&req, || p.solve(&auto));
        assert!(matches!(result, Err(Error::Limit(_))));
        assert_eq!(trace.outcome, "limit");
        assert!(trace.attempts.iter().all(|a| a.solver == "pluto"));
    }
    let goals = Goals::new().tie_break(["unknown"]);
    let invalid = Solver::Auto(AffineOptions { goals, ..opts });
    let (result, trace) = Explanation::run(&Request::default(), || p.solve(&invalid));
    assert!(matches!(result, Err(Error::Invalid(_))));
    assert_eq!(trace.attempts.len(), 1);
    Ok(())
}

#[test]
fn a_spent_budget_of_the_first_solver_starts_the_second() -> Result<()> {
    let p: Problem = "domain={A[i,j,k]:0<=i,j,k<4; B[i,j,k]:0<=i,j,k<4}
        feed={A[i,j,k]->B[i,j,k]}"
        .parse()?;
    let mut rescued = 0;
    for budget in 1..=8 {
        let opts = AffineOptions { fusion: Fusion::Joint, budget, ..Default::default() };
        let first = pluto(&p, &opts);
        let second = p.solve(&Solver::Feautrier(opts.clone()));
        let auto = Solver::Auto(opts);
        let (result, trace) = Explanation::run(&Request::default(), || p.solve(&auto));
        assert_eq!(result.is_ok(), first.is_ok() || second.is_ok());
        let retried = trace.attempts.iter().any(|a| a.solver == "feautrier");
        assert_eq!(retried, first.is_err());
        if let Ok(schedule) = result {
            assert!(schedule.guarantees(&p.channel(Kind::Before))?);
            rescued += usize::from(matches!(first, Err(Error::Limit(_))));
        }
    }
    assert!(rescued > 0);
    Ok(())
}

#[test]
fn a_limit_of_the_first_solver_outlasts_a_stall_of_the_second() -> Result<()> {
    let p: Problem = "domain={A[i,j,k]:0<=i,j,k<4; B[]}
        next={A[i,j,k]->A[i,j,k+1]}
        self={B[]->B[]}"
        .parse()?;
    let opts = AffineOptions { fusion: Fusion::Joint, budget: 1, ..Default::default() };
    assert!(matches!(pluto(&p, &opts), Err(Error::Limit(_))));
    assert!(matches!(p.solve(&Solver::Auto(opts)), Err(Error::Limit(_))));
    Ok(())
}

#[test]
fn a_coefficient_too_wide_for_the_model_does_not_end_the_solve() -> Result<()> {
    let p: Problem = "domain={ A[i]; B[i] }\nr={ A[10000000000000000000*i]->B[i] }".parse()?;
    for fusion in [Fusion::Auto, Fusion::Separate] {
        let schedule = pluto(&p, &AffineOptions { fusion, ..AffineOptions::default() })?;
        assert!(schedule.guarantees(&p.channel(Kind::Before))?);
    }
    Ok(())
}
