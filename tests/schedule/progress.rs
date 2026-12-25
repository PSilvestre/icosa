use crate::nm;
use icosa::{Error, Point, Problem, Relation, Request, Result, Set, schedule::OrderFailure};

#[test]
fn publication_must_precede_each_decision_even_when_bodies_may_be_skipped() -> Result<()> {
    let problem: Problem = "domain = [N] -> { Pub[i] : 0 <= i < N; Test[i] : 0 <= i < N }
        publish = { Pub[i] -> Test[i] }
        similar = { Test[i] ~! Pub[i+1] }"
        .parse()?;
    let order: Relation = "[N] -> { Pub[i] -> Test[i] : 0 <= i < N }".parse()?;
    problem.check_order(&order)?;
    let candidates =
        [(Relation::default(), OrderFailure::Unordered), (order.reverse(), OrderFailure::Reversed)];
    for (candidate, reason) in candidates {
        let Err(Error::Violation(pair)) = problem.check_order(&candidate) else {
            panic!("expected a publication witness")
        };
        assert_eq!((pair.rule, pair.reason), (Some(nm("publish")), reason));
        let i = pair.before.coordinates[0].clone();
        assert!(i >= 0.into() && i < pair.parameters[&nm("N")]);
        assert_eq!(pair.before, Point::new("Pub", [i.clone()]));
        assert_eq!(pair.after, Point::new("Test", [i]));
    }
    Ok(())
}

#[test]
fn malformed_orders_are_not_dependence_conflicts() -> Result<()> {
    let problem: Problem = "domain = { X[i] : 0 <= i <= 2 }".parse()?;
    for invalid in [
        "{ X[0] -> X[0] }",
        "{ X[0] -> X[1]; X[1] -> X[0] }",
        "{ X[0] -> X[1]; X[1] -> X[2] }",
        "{ X[0] -> X[3] }",
    ] {
        assert!(matches!(problem.check_order(&invalid.parse()?), Err(Error::Invalid(_))));
    }
    Ok(())
}

#[test]
fn placing_an_infinite_stream_before_a_wait_blocks_only_the_wait() -> Result<()> {
    let problem: Problem = "domain = { Work[i] : i >= 0; Wait[] }
        next = { Work[i] -> Work[i+1] }
        after = { Work[0] -> Wait[] }"
        .parse()?;
    let order: Relation = "[N] -> { Work[i] -> Work[j] : 0 <= i < j;
           Work[i] -> Wait[] : i >= 0 and (i <= N or N < 0) }"
        .parse()?;
    problem.check_order(&order)?;
    let past = order.reverse();
    let blocked = past.infinite_fibers()?;
    assert!(blocked.is_equal(&"[N] -> { Wait[] : N < 0 }".parse()?)?);
    assert!(matches!(
        Request::new(Some(0), None).run(|| past.infinite_fibers()),
        Err(Error::Limit(_))
    ));
    Ok(())
}

#[test]
fn an_infinite_past_can_exist_without_a_first_event_or_a_cycle() -> Result<()> {
    let events: Set = "{ X[i] : i <= 0 }".parse()?;
    let order = events.lex_less_than(&events)?;
    let problem = Problem::new(events.clone(), [])?;
    problem.check_order(&order)?;
    assert!(order.reverse().infinite_fibers()?.is_equal(&events)?);
    assert!(order.infinite_fibers()?.is_empty()?);
    Ok(())
}
