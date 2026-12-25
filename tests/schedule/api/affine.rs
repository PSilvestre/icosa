use crate::pluto;
use icosa::schedule::explain::Explanation;
use icosa::{Error, Fusion, Goals, Kind, LimitReason, Pluto, Problem, Request, Result, Solver};

const RETRY: &str = include_str!("../../data/affine_retry.poly");

#[test]
fn first_success_preserves_pluto_and_its_cost() -> Result<()> {
    let p: Problem = "domain={A[i]:0<=i<=5; B[]}\nnext={A[i]->A[i+1]}".parse()?;
    let opts = Pluto { goals: Goals::new().tie_break(["B", "A"]), ..Default::default() };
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
    let opts = Pluto { goals: Goals::new().tie_break(["B", "A"]), ..Default::default() };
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
    assert!(matches!(short.run(solve), Err(Error::Limit(LimitReason::RequestWork))));
    Ok(())
}

#[test]
fn only_a_stalled_search_can_start_the_second_solver() -> Result<()> {
    let p: Problem = RETRY.parse()?;
    let opts = Pluto { fusion: Fusion::Joint, ..Default::default() };
    let auto = Solver::Auto(opts.clone());
    for req in [Request::new(Some(1), None), Request::default().with_workspace_limit(0)] {
        let (result, trace) = Explanation::run(&req, || p.solve(&auto));
        assert!(matches!(result, Err(Error::Limit(_))));
        assert_eq!(trace.outcome, "limit");
        assert!(trace.attempts.iter().all(|a| a.solver == "pluto"));
    }
    let invalid = Solver::Auto(Pluto { goals: Goals::new().tie_break(["unknown"]), ..opts });
    let (result, trace) = Explanation::run(&Request::default(), || p.solve(&invalid));
    assert!(matches!(result, Err(Error::Invalid(_))));
    assert_eq!(trace.attempts.len(), 1);
    Ok(())
}
