mod reduction;
mod symbolic;
use crate::{nm, shared};
use icosa::schedule::{Conflict, ConflictKind, CycleAnalysis, CycleProof};
use icosa::{
    Error, Goals, Point, Problem, Request, Result, Values,
    schedule::{Kind, SharedOptions},
};

const BUDGET: usize = CycleAnalysis::DEFAULT_BUDGET;

fn prove_cycle(problem: &Problem, fixed: &Values) -> Result<CycleProof> {
    match problem.analyze_cycle(fixed, BUDGET)? {
        CycleAnalysis::Cycle(proof) => Ok(proof),
        other => panic!("expected a cycle, got {other:?}"),
    }
}

fn replay(problem: &Problem, conflict: &Conflict) -> Result<()> {
    for (i, edge) in conflict.witnesses().iter().enumerate() {
        let rule = problem.rules().iter().find(|r| r.name() == edge.rule).unwrap();
        assert_eq!(rule.kind(), Kind::Before);
        let pairs = rule.pairs().pairs(&edge.parameters, 32)?;
        assert!(pairs.contains(&(edge.before.clone(), edge.after.clone())));
        let others = problem.rules().iter().filter(|r| {
            r.name() != edge.rule && conflict.rules().iter().any(|&name| name == r.name())
        });
        let reduced = Problem::new(problem.domain().clone(), others.cloned())?;
        if let Some(clock) = conflict.clocks().get(i) {
            let schedule = reduced.check_clock(clock.clone())?;
            assert!(!schedule.guarantees(rule.pairs())?);
        } else {
            reduced.linearize(&edge.parameters, 32)?;
        }
    }
    Ok(())
}

#[test]
fn named_cycle_keeps_each_instance_of_a_recurrence() -> Result<()> {
    let problem: Problem = "domain = { A[i] : 0 <= i <= 2; B[] }
        next = { A[i] -> A[i+1] }
        wrap = { A[2] -> A[0] }
        tail = { A[0] -> B[] }
        outside = { A[3] -> A[0] }
        pair = { A[2] ~! A[0] }
        hint = { B[] ~ A[0] }"
        .parse()?;
    let conflict = problem.diagnose(&SharedOptions::default(), &Values::new(), 4)?.unwrap();
    assert_eq!(conflict.kind(), ConflictKind::Cycle);
    assert_eq!(conflict.rules(), [nm("next"), nm("wrap")]);
    let edges = conflict.witnesses();
    assert_eq!(edges.len(), 3);
    for (i, edge) in edges.iter().enumerate() {
        assert_eq!(edge.after, edges[(i + 1) % edges.len()].before);
    }
    assert_eq!(conflict.clocks(), []);
    check_rendering(&conflict);
    replay(&problem, &conflict)
}

fn check_rendering(conflict: &Conflict) {
    let graph = conflict.dot();
    assert!(graph.contains(r#""A" -> "A" [label="wrap: A[2] -> A[0]"]"#));
    assert_eq!(graph.matches("next").count(), 1);
    assert!(!graph.contains('B'));
    assert_eq!(
        conflict.sre(),
        concat!(
            "A[0] = f_A(A[2])  // [\"wrap\"]\n",
            "A[1] = f_A(A[0])  // [\"next\"]\n",
            "A[2] = f_A(A[1])  // [\"next\"]\n"
        )
    );
}

#[test]
fn deletion_can_replace_the_first_cycle() -> Result<()> {
    let problem: Problem = "domain={ A[]; B[]; C[] }
        first={ A[] -> B[] }
        second={ B[] -> A[]; C[] -> C[] }"
        .parse()?;
    let conflict = problem.diagnose_cycle(&Values::new(), 3)?.unwrap();
    assert_eq!(conflict.rules(), [nm("second")]);
    let [edge] = conflict.witnesses() else { panic!("expected a self edge") };
    assert_eq!(edge.before, Point::new("C", Vec::<i32>::new()));
    assert_eq!(edge.before, edge.after);
    replay(&problem, &conflict)
}

#[test]
fn different_parameter_values_do_not_make_a_cycle() -> Result<()> {
    let problem: Problem = "domain = [N] -> { A[]; B[]; C[] }
        copy = [N] -> { A[] -> B[] : N = 0 }
        forward = [N] -> { A[] -> B[] : N = 0 }
        backward = [N] -> { B[] -> A[] : N = 1 }
        tail = { A[] -> C[] }
        pair = { B[] ~! C[] }
        near = { A[] ~ B[] }"
        .parse()?;
    let goals = Goals::new().parallel([("copy", 1)]).tier([("pair", 2), ("near", 1)]);
    let strategy = SharedOptions { goals, ..SharedOptions::default() };
    let params = Values::from([("N".into(), 0.into())]);
    assert!(problem.diagnose_cycle(&params, 8)?.is_none());
    let conflict = problem.diagnose(&strategy, &params, 8)?.unwrap();
    assert_eq!(conflict.kind(), ConflictKind::Exhausted);
    assert_eq!(conflict.rules(), [nm("forward"), nm("backward")]);
    let [forward, backward] = conflict.witnesses() else { panic!("expected two witnesses") };
    assert_eq!(forward.parameters[&nm("N")], 0.into());
    assert_eq!(backward.parameters[&nm("N")], 1.into());
    assert_eq!(conflict.clocks().len(), 2);
    assert!(conflict.dot().contains("at {N: 1}"));
    assert!(conflict.sre().contains(r#"A[] = f_A(B[])  // ["backward"] at {N: 1}"#));
    replay(&problem, &conflict)
}

#[test]
fn widening_the_clock_family_removes_the_conflict() -> Result<()> {
    let problem: Problem = "domain={ A[i] : 0<=i<3 }
        reverse={ A[i] -> A[i-1] }
        impossible={ A[0] ~! A[2] }"
        .parse()?;
    let weights = vec![("impossible".into(), 0, 100)];
    let mut strategy = SharedOptions { weights, ..SharedOptions::default() };
    let conflict = problem.diagnose(&strategy, &Values::new(), 3)?.unwrap();
    assert_eq!(conflict.kind(), ConflictKind::Exhausted);
    assert_eq!(conflict.rules(), [nm("reverse")]);
    replay(&problem, &conflict)?;
    strategy.coefficients.push(vec![-1]);
    assert!(problem.diagnose(&strategy, &Values::new(), 3)?.is_none());
    Ok(())
}

#[test]
fn a_storage_order_can_turn_a_legal_placement_into_a_cycle() -> Result<()> {
    let placement = "domain={ P[i]:0<=i<4; R[i]:0<=i<4 }
        read={ P[i] -> R[i] }
        late={ P[3] ~! R[0] }
        force={ P[3] -> R[0] }";
    let strategy = SharedOptions { max_offset: 3, ..SharedOptions::default() };
    let problem: Problem = placement.parse()?;
    assert!(problem.diagnose(&strategy, &Values::new(), 8)?.is_none());
    let edited: Problem = format!("{placement}\nreuse={{ R[0] -> P[3] }}").parse()?;
    let conflict = edited.diagnose(&strategy, &Values::new(), 8)?.unwrap();
    assert_eq!(conflict.kind(), ConflictKind::Cycle);
    assert_eq!(conflict.rules(), [nm("force"), nm("reuse")]);
    replay(&edited, &conflict)
}

#[test]
fn symbolic_witness_on_an_unbounded_domain_preserves_large_coordinates() -> Result<()> {
    let problem: Problem = "domain = [N] -> { A[i] : i >= N }
        reverse = [N] -> { A[N+1] -> A[N] : N > 9223372036854775807 }"
        .parse()?;
    let strategy = SharedOptions::default();
    let conflict = problem.diagnose_family(&strategy)?.unwrap();
    assert_eq!(conflict.kind(), ConflictKind::Exhausted);
    let [edge] = conflict.witnesses() else { panic!("expected one named edge") };
    assert!(edge.parameters[&nm("N")] > i64::MAX.into());
    assert_eq!(edge.after.coordinates[0], edge.parameters[&nm("N")]);
    assert_eq!(edge.before.coordinates[0], &edge.parameters[&nm("N")] + 1);
    replay(&problem, &conflict)?;
    assert_eq!(problem.diagnose(&strategy, &Values::new(), 4), Err(Error::Missing("N".into())));
    Ok(())
}

#[test]
fn a_limit_during_reduction_invalidates_the_diagnosis() -> Result<()> {
    let problem: Problem = "domain={ A[0]; A[1] }
        reverse={ A[1] -> A[0] }"
        .parse()?;
    // The reversed tie refutes the only slope before a graph probe.
    // Removing it needs a probe to certify the remaining rules.
    let strategy =
        SharedOptions { coefficients: vec![vec![0]], budget: 0, ..SharedOptions::default() };
    assert!(matches!(shared(&problem, &strategy), Err(Error::Exhausted)));
    assert!(matches!(problem.diagnose_family(&strategy), Err(Error::Limit(_))));
    Ok(())
}

#[test]
fn incomplete_search_or_enumeration_never_certifies_a_core() -> Result<()> {
    let problem: Problem = "domain={ A[0]; B[0] }
        forward={ A[0] -> B[0] }
        backward={ B[0] -> A[0] }"
        .parse()?;
    let params = Values::new();
    let zero = SharedOptions { budget: 0, ..SharedOptions::default() };
    assert!(matches!(problem.diagnose(&zero, &params, 2), Err(Error::Limit(_))));
    let strategy = SharedOptions::default();
    assert!(matches!(problem.diagnose(&strategy, &params, 1), Err(Error::Limit(_))));
    let request = Request::new(Some(0), None);
    assert!(matches!(
        request.run(|| problem.diagnose(&strategy, &params, 2)),
        Err(Error::Limit(_))
    ));
    let bad = SharedOptions { goals: Goals::new().tier([("unknown", 1)]), ..strategy };
    assert!(matches!(problem.diagnose(&bad, &params, 2), Err(Error::Invalid(_))));
    Ok(())
}
