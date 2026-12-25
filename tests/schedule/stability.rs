use crate::shared;
use icosa::schedule::ClockChange;
use icosa::{
    Edit, Error, Goals, Point, Problem, Request, Result, Schedule, Solver, schedule::SharedOptions,
};

#[test]
fn equal_cost_retains_the_previous_clock_unless_ties_are_explicit() -> Result<()> {
    let p: Problem = "domain={ A[]; B[] }".parse()?;
    let s = SharedOptions::default();
    let mut old = shared(&p, &s)?.clock().unwrap();
    old.order.reverse();
    old.order[0].1 = 1;
    let (answer, reason) = p.reschedule(&s, &old)?;
    assert_eq!(answer.clock(), Some(old.clone()));
    assert_eq!(reason, ClockChange::Retained);
    let explicit = SharedOptions { goals: Goals::new().tie_break(["A"]), ..s.clone() };
    let (answer, reason) = p.reschedule(&explicit, &old)?;
    assert_eq!(reason, ClockChange::TieOrder);
    assert_eq!(answer.clock().unwrap().order, [("A".into(), 0), ("B".into(), 1)]);
    let narrow = SharedOptions { max_offset: 0, ..s };
    assert_eq!(p.reschedule(&narrow, &old)?.1, ClockChange::OutsideFamily);
    Ok(())
}

#[test]
fn explain_the_first_changed_tier_using_current_weights() -> Result<()> {
    let p: Problem = "domain={A[i]:0<=i<=4; B[0]}
        early={A[0]~B[0]}
        late={A[4]~B[0]}"
        .parse()?;
    let strategy = |a, b| SharedOptions {
        goals: Goals::new().tier([("early", a), ("late", b)]),
        ..SharedOptions::default()
    };
    let old = shared(&p, &strategy(2, 1))?.clock().unwrap();
    let (selected, change) = p.reschedule(&strategy(1, 2), &old)?;
    assert_eq!(selected.clock(), shared(&p, &strategy(1, 2))?.clock());
    assert_eq!(
        change,
        ClockChange::Improved { priority: 0, before: Some(8.into()), after: 4.into() }
    );
    let tie = strategy(1, 1);
    let (kept, why) = p.reschedule(&tie, &selected.clock().unwrap())?;
    assert_eq!(why, ClockChange::Retained);
    assert_eq!(kept.clock(), selected.clock());
    Ok(())
}

#[test]
fn an_edited_order_has_a_replayable_witness() -> Result<()> {
    let s = SharedOptions::default();
    let p: Problem = "domain={A[0]; B[0]}".parse()?;
    let old = shared(&p, &s)?.clock().unwrap();
    let q: Problem = "domain={A[0]; B[0]}
        move={B[0]->A[0]}"
        .parse()?;
    let (new, change) = q.reschedule(&s, &old)?;
    let ClockChange::Violation(pair) = change else { panic!() };
    assert_eq!(pair.rule, Some("move".into()));
    assert_eq!(pair.before, Point::new("B", [0]));
    assert_eq!(pair.after, Point::new("A", [0]));
    let error = q.check_clock(old.clone()).unwrap_err();
    assert_eq!(error, Error::Violation(pair));
    assert!(new.guarantees(&"{B[0]->A[0]}".parse()?)?);
    let request = Request::new(Some(0), None);
    assert!(matches!(request.run(|| q.reschedule(&s, &old)), Err(Error::Limit(_))));
    Ok(())
}

#[test]
fn only_a_solved_or_checked_clock_is_kept() -> Result<()> {
    let p: Problem = "domain={A[i]:0<=i<4}\nstep={A[i]->A[i+1]}".parse()?;
    let schedule = shared(&p, &SharedOptions::default())?;
    let clock = schedule.clock().unwrap();
    assert_eq!(p.check_clock(clock.clone())?.clock(), Some(clock));
    let tiled = schedule.edit(&[Edit::Tile { path: vec![], sizes: vec![2] }])?;
    let saved = Schedule::from_json(&schedule.to_json()?)?;
    for derived in [tiled, saved, schedule.serial(), p.solve(&Solver::default())?] {
        assert_eq!(derived.clock(), None);
        assert!(derived.guarantees(p.rules()[0].pairs())?);
    }
    Ok(())
}
