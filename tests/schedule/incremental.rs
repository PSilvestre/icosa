use crate::{pluto, shared};
use icosa::schedule::{Clock, SharedCache};
use icosa::{
    Error, Goals, Int, LimitReason, Pluto, Problem, Request, Result, SharedOptions, Simplex,
    Solver, Work,
};

fn solve(cache: &mut SharedCache, p: &Problem, s: &SharedOptions) -> Result<(Clock, usize)> {
    let request = Request::default();
    let answer = request.run(|| p.shared_clock_cached(s, cache))?;
    let clock = answer.clock().unwrap();
    assert_eq!(shared(p, s)?.clock().as_ref(), Some(&clock));
    Ok((clock, request.count(Work::Distance)))
}

#[test]
fn changed_weights_placement_and_scope_reuse_only_identical_projections() -> Result<()> {
    let text = "domain={A[i]:0<=i<=4; B[0]}
        place={A[1]->B[0]}
        early={A[0]~B[0]}
        late={A[4]~B[0]}";
    let p: Problem = text.parse()?;
    let mut cache = SharedCache::default();
    let mut strategy = SharedOptions {
        goals: Goals::new().tier([("early", 2), ("late", 1)]),
        ..SharedOptions::default()
    };
    let (first, cold) = solve(&mut cache, &p, &strategy)?;
    assert_eq!(cold, 3);
    strategy.goals = Goals::new().tier([("early", 1), ("late", 2)]);
    let (second, warm) = solve(&mut cache, &p, &strategy)?;
    assert_ne!(first, second);
    assert_eq!(warm, 0);
    let moved = text.replace("A[1]", "A[2]");
    assert_eq!(solve(&mut cache, &moved.parse()?, &strategy)?.1, 1);
    let clipped = moved.replace("i<=4", "i<=3").parse()?;
    let (third, changed) = solve(&mut cache, &clipped, &strategy)?;
    assert_ne!(third, second);
    // The domain guard changed in every scoped formula.
    assert_eq!(changed, 3);
    strategy.coefficients = vec![vec![0]];
    assert_eq!(solve(&mut cache, &clipped, &strategy)?.1, 3);
    Ok(())
}

#[test]
fn a_warm_cache_never_skips_feasibility_or_reuses_a_clock() -> Result<()> {
    let p: Problem = "domain={A[0];B[0]}\ndata={A[0]->B[0]}".parse()?;
    let mut cache = SharedCache::default();
    let s = SharedOptions::default();
    p.shared_clock_cached(&s, &mut cache)?;
    let short = SharedOptions { budget: 0, ..s.clone() };
    let failure = p.shared_clock_cached(&short, &mut cache).unwrap_err();
    assert!(matches!(failure, Error::Limit(_)));
    assert_eq!(failure, shared(&p, &short).unwrap_err());
    let cycle: Problem = "domain={A[0];B[0]}\ndata={A[0]->B[0];B[0]->A[0]}".parse()?;
    let failure = cycle.shared_clock_cached(&s, &mut cache).unwrap_err();
    assert_eq!(failure, Error::Exhausted);
    assert_eq!(failure, shared(&cycle, &s).unwrap_err());
    assert_eq!(solve(&mut cache, &p, &s)?.1, 0);
    Ok(())
}

#[test]
fn repeated_projections_share_work_but_keep_each_order_and_goal() -> Result<()> {
    let p: Problem = "domain={A[0];B[0];C[0]}
        chain={A[0]->B[0]; B[0]->C[0]}
        near={A[0]~B[0]}"
        .parse()?;
    let mut cache = SharedCache::default();
    let s = SharedOptions {
        goals: Goals::new().lifetime([("chain", 1)]).tier([("near", 2)]),
        ..SharedOptions::default()
    };
    assert_eq!(solve(&mut cache, &p, &s)?.1, 1);
    let reversed: Problem = "domain={A[0];B[0];C[0]}
        chain={C[0]->B[0]; B[0]->A[0]}
        near={A[0]~B[0]}"
        .parse()?;
    let (clock, work) = solve(&mut cache, &reversed, &s)?;
    assert_eq!(work, 0);
    assert_eq!(clock.order[0].0, "C".into());
    Ok(())
}

#[test]
fn interrupted_edit_preserves_the_last_checked_working_set() -> Result<()> {
    let original: Problem = "domain={A[0];B[0]}\nedge={A[0]->B[0]}".parse()?;
    let edited: Problem = "domain={A[1];B[0]}\nedge={A[1]->B[0]}".parse()?;
    let s = SharedOptions::default();
    let mut cache = SharedCache::default();
    solve(&mut cache, &original, &s)?;
    let request = Request::new(Some(1), None);
    assert_eq!(
        request.run(|| edited.shared_clock_cached(&s, &mut cache)).unwrap_err(),
        Error::Limit(LimitReason::RequestWork)
    );
    assert_eq!(request.count(Work::Distance), 1);
    assert_eq!(solve(&mut cache, &original, &s)?.1, 0);
    assert_eq!(solve(&mut cache, &edited, &s)?.1, 1);
    assert_eq!(solve(&mut cache, &original, &s)?.1, 1);
    Ok(())
}

#[test]
fn edited_workspace_matches_fresh_queries_after_interrupted_repair() -> Result<()> {
    let mut fresh = Simplex::new(1);
    fresh.constrain(&[1.into(), 0.into()])?;
    fresh.constrain(&[(-2).into(), 3.into()])?;
    let mut warm = fresh.clone().into_workspace();
    let x = vec![Int::from(1)];
    warm.maximize(&x)?;
    let request = Request::new(Some(1), None);
    assert_eq!(
        request.run(|| warm.maximize_integer(&x)),
        Err(Error::Limit(LimitReason::RequestWork))
    );
    assert_eq!(request.count(Work::Cut), 1);
    let tighter = [Int::from(-1), Int::ZERO];
    fresh.constrain(&tighter)?;
    warm.constrain(&tighter)?;
    let objective = std::slice::from_ref(&x);
    assert_eq!(warm.lex_min(objective)?, fresh.clone().lex_min(objective)?);
    assert_eq!(warm.maximize_integer(&x)?, fresh.clone().maximize_integer(&x)?);
    assert_eq!(warm.maximize(&x)?, fresh.maximize(&x)?);
    Ok(())
}

#[test]
fn mirror_and_reorder_equal_cost_rules_without_changing_branching() -> Result<()> {
    let mut results = vec![];
    for rules in [
        "early={A[0]~B[0]}\nlate={A[4]~B[0]}",
        "late={B[0]~A[4]}\nearly={B[0]~A[0]}",
        "late={A[4]~B[0];B[0]~A[4]}\nearly={B[0]~A[0];A[0]~B[0]}",
    ] {
        let p: Problem = format!("domain={{A[i]:0<=i<=4; B[0]}}\n{rules}").parse()?;
        let request = Request::default();
        let clock = request.run(|| shared(&p, &SharedOptions::default()))?.clock().unwrap();
        assert_eq!(request.count(Work::Distance), 2);
        results.push((clock, request.count(Work::Feasibility)));
    }
    assert!(results.windows(2).all(|pair| pair[0] == pair[1]));
    Ok(())
}

#[test]
fn reverse_proximity_is_the_same_objective_across_affine_engines() -> Result<()> {
    let mut results = vec![];
    let options = Pluto { goals: Goals::new().tier([("pair", 2)]), ..Pluto::default() };
    for pairs in ["A[i]~B[i+1]", "B[i+1]~A[i]", "A[i]~B[i+1];B[i+1]~A[i]"] {
        let p: Problem = format!(
            "domain={{A[i]:0<=i<=3; B[i]:0<=i<=3}}
            run={{A[i]->A[i+1];B[i]->B[i+1]}}
            pair={{{pairs}}}"
        )
        .parse()?;
        let banded = pluto(&p, &options)?;
        let carry = p.solve(&Solver::Feautrier(options.clone()))?;
        results.push([banded, carry].map(|s| (s.rows().unwrap(), s.notes().order.clone())));
    }
    assert!(results.windows(2).all(|pair| pair[0] == pair[1]));
    Ok(())
}
