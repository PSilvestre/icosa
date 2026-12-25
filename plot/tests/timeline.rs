use icosa::schedule::memory::{LiveRange, Memory};
use icosa::schedule::{Plan, Step};
use icosa::{Error, LimitReason, Point, Problem, SharedOptions, Values};
use icosa_plot::{Result, conflict, diagnostic, memory, plan, problem};

fn point(name: &str) -> Point {
    Point::new(name, [] as [i32; 0])
}

#[test]
fn unordered_writers_distinguish_one_conflict_from_two_possible_orders() -> Result<()> {
    let access = icosa::Accesses {
        must_writes: "{ A[] -> X[]; B[] -> X[] }".parse()?,
        ..icosa::Accesses::default()
    };
    let domain = "{ A[]; B[] }".parse()?;
    let facts = access.analyze_order(&domain, &icosa::Relation::default())?;
    let params = Values::new();
    assert!(icosa_plot::dependences(&facts, &params, 2).is_err());
    let svg = icosa_plot::dependences(&facts, &params, 3)?.svg();
    let (conflicts, possible) = svg.split_once("Possible dependences").unwrap();
    assert_eq!(conflicts.matches("No guaranteed order").count(), 1);
    assert!(conflicts.contains("A[] — B[]"));
    assert!(!conflicts.contains('→'));
    assert!(possible.contains("A[] → B[]"));
    assert!(possible.contains("B[] → A[]"));
    Ok(())
}

#[test]
fn reuse_follows_last_read_and_counts_siblings_together() -> Result<()> {
    let model: Problem = "domain={A[];B[];C[];D[]}
        read={A[]->B[]}
        order={A[]->D[]}"
        .parse()?;
    let steps = Plan(vec![
        Step::Sequence(vec![point("A")]),
        Step::Unordered(vec![point("B"), point("C")]),
        Step::Sequence(vec![point("D")]),
    ]);
    let checked = model.check_plan(steps, &Values::new(), 4)?;
    assert!(plan(&checked, 3).is_err());
    let timeline = plan(&checked, 4)?.svg();
    assert!(timeline.contains("Parallel"));
    assert!(timeline.contains("Sequence"));
    let storage = Memory::new()
        .buffer("A", 10, ["read"])
        .buffer("C", 6, [] as [&str; 0])
        .buffer("D", 8, [] as [&str; 0])
        .measure(&checked)?;
    let ranges = storage.live_ranges().map(|(p, range)| (p.clone(), range)).collect::<Vec<_>>();
    assert_eq!(
        ranges,
        vec![
            (point("A"), LiveRange { start: 0, end: 1, bytes: 10 }),
            (point("C"), LiveRange { start: 1, end: 1, bytes: 6 }),
            (point("D"), LiveRange { start: 2, end: 2, bytes: 8 }),
        ]
    );
    assert_eq!(storage.assignments()[&point("A")], storage.assignments()[&point("D")]);
    let svg = memory(&storage, 4)?.svg();
    assert!(svg.contains("Peak live 16 B"));
    assert!(svg.contains("First peak at execution group 1"));
    assert!(memory(&storage, 3).is_err());
    Ok(())
}

#[test]
fn failed_order_check_and_work_limits_do_not_imply_cycles() -> Result<()> {
    let model: Problem = "domain={A[];B[]}\nread={A[]->B[]}".parse()?;
    for (step, title) in [
        (Step::Unordered(vec![point("A"), point("B")]), "Missing order"),
        (Step::Sequence(vec![point("B"), point("A")]), "Order violation"),
    ] {
        let failure = model.check_plan(Plan(vec![step]), &Values::new(), 2).unwrap_err();
        let svg = diagnostic(&failure, 2)?.svg();
        assert!(svg.contains(title) && svg.contains("read"));
    }
    let failure = Error::Limit(LimitReason::RequestWork);
    assert!(diagnostic(&failure, 1)?.svg().contains("Undecided"));
    Ok(())
}

#[test]
fn cycle_proof_is_local_to_the_parameter_assignment() -> Result<()> {
    let model: Problem = "domain=[N]->{A[];B[]}
        forward={A[]->B[]}
        backward=[N]->{B[]->A[]:N=1}"
        .parse()?;
    let params = Values::from([("N".into(), 1.into())]);
    assert!(problem(&model, &params, true, 2)?.svg().contains("Concrete cycle"));
    assert!(problem(&model, &params, false, 1).is_err());
    let params = Values::from([("N".into(), 0.into())]);
    assert!(problem(&model, &params, true, 2)?.svg().contains("Checked execution"));
    let rules = problem(&model, &params, false, 2)?.svg();
    assert!(rules.contains("forward") && !rules.contains("backward"));
    Ok(())
}

#[test]
fn incompatible_parameters_keep_distinct_witnesses() -> Result<()> {
    let model: Problem = "domain=[N]->{A[];B[]}
        forward=[N]->{A[]->B[]:N=0}
        backward=[N]->{B[]->A[]:N=1}"
        .parse()?;
    let proof = model.diagnose_family(&SharedOptions::default())?.unwrap();
    assert!(conflict(&proof, 1).is_err());
    let svg = conflict(&proof, 2)?.svg();
    assert!(svg.contains("Clock family exhausted"));
    assert!(svg.contains("N = 0") && svg.contains("N = 1"));
    Ok(())
}
