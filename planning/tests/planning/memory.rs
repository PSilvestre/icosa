use icosa::schedule::{Plan, Step};
use icosa::{
    Error, Expr, Point, Problem, Request, Values,
    runtime::{Limit, Work},
    schedule::OrderFailure,
};
use icosa_planning::memory::{self, Memory};

type Result<T> = std::result::Result<T, memory::Error>;

const NO_READS: [&str; 0] = [];

fn point(name: &str) -> Point {
    Point::new(name, [] as [i32; 0])
}

fn under<T>(request: &Request, operation: impl FnOnce() -> Result<T>) -> Result<T> {
    request.run(|| Ok(operation()))?
}

fn stream() -> Result<(Problem, Memory, Values)> {
    let problem: Problem = "domain=[N]->{A[i]:0<=i<N;B[i]:0<=i<N}
        read=[N]->{A[i]->B[i]}
        sequence=[N]->{A[i]->A[i+1]}"
        .parse()?;
    let memory = Memory::new().buffer("A", 128, ["read"]);
    let params = Values::from([("N".into(), 8.into())]);
    Ok((problem, memory, params))
}

#[test]
fn interleave_producers_and_consumers_instead_of_retaining_a_batch() -> Result<()> {
    let (problem, memory, params) = stream()?;
    let original = problem.linearize(&params, 16)?;
    let base = memory.analyze(&problem, original.into_plan(), &params, 16)?;
    assert_eq!(base.peak_bytes(), 1024);
    let out = memory.schedule(&problem, &params, 16)?;
    assert_eq!(out.peak_bytes(), 128);
    assert_eq!(out.capacities(), [128]);
    assert_eq!(out.assignments().len(), 8);
    assert!(out.assignments().values().all(|&slot| slot == 0));
    assert!(out.checked().guarantees(&"{B[i]->A[i+1]:0<=i<7}".parse()?)?);
    Ok(())
}

#[test]
fn memory_planning_respects_both_limits() -> Result<()> {
    let (problem, memory, params) = stream()?;
    let req = Request::default();
    under(&req, || memory.schedule(&problem, &params, 16))?;
    assert!(matches!(
        memory.schedule(&problem, &params, 14),
        Err(memory::Error::Icosa(Error::Limit(_)))
    ));
    let req = Request::new(Some(req.total() - 1), None);
    assert!(matches!(
        under(&req, || memory.schedule(&problem, &params, 16)),
        Err(memory::Error::Icosa(Error::Limit(Limit::Work)))
    ));
    Ok(())
}

#[test]
fn fanout_lives_through_the_last_read_and_same_step_outputs_overlap_inputs() -> Result<()> {
    let problem: Problem = "domain={A[];B[];C[];D[]}
        read={A[]->B[];A[]->C[]}
        again={A[]->B[]}
        order={A[]->D[]}"
        .parse()?;
    let memory = Memory::new()
        .buffer("A", 10, ["read", "again"])
        .buffer("B", 2, NO_READS)
        .buffer("C", 6, NO_READS)
        .buffer("D", 8, NO_READS);
    let seq = Plan(vec![Step::Sequence(["A", "B", "C", "D"].map(point).to_vec())]);
    let out = memory.analyze(&problem, seq, &Values::new(), 4)?;
    assert_eq!(out.peak_bytes(), 16);
    assert_eq!(out.reserved_bytes(), 16);
    let slots = out.assignments();
    assert_eq!(slots[&point("B")], slots[&point("C")]);
    assert_ne!(slots[&point("A")], slots[&point("C")]);
    assert_eq!(slots[&point("A")], slots[&point("D")]);
    Ok(())
}

#[test]
fn an_unordered_group_cannot_reuse_a_buffer_released_by_a_sibling() -> Result<()> {
    let problem: Problem = "domain={A[];B[];C[];D[]}\nread={A[]->B[]}".parse()?;
    let memory = Memory::new()
        .buffer("A", u64::MAX, ["read"])
        .buffer("C", u64::MAX, NO_READS)
        .buffer("D", 1, NO_READS);
    for group in [["B", "C", "D"], ["D", "C", "B"]] {
        let plan = Plan(vec![
            Step::Sequence(vec![point("A")]),
            Step::Unordered(group.map(point).to_vec()),
        ]);
        let out = memory.analyze(&problem, plan, &Values::new(), 4)?;
        assert_eq!(out.peak_bytes(), 2 * u128::from(u64::MAX) + 1);
        assert_eq!(out.capacities().len(), 3);
        assert!(!out.checked().guarantees(&"{B[]->C[]}".parse()?)?);
    }
    let plan = Plan(vec![Step::Unordered(["A", "B", "C", "D"].map(point).to_vec())]);
    assert!(matches!(
        memory.analyze(&problem, plan, &Values::new(), 4),
        Err(memory::Error::Icosa(Error::Violation(pair))) if pair.reason == OrderFailure::Unordered
    ));
    Ok(())
}

#[test]
fn reuse_idle_slots_across_unordered_groups_independently_of_display_order() -> Result<()> {
    let p: Problem = "domain={A[];B[];C[];D[]}".parse()?;
    let memory = Memory::new()
        .buffer("A", 5, NO_READS)
        .buffer("B", 10, NO_READS)
        .buffer("C", 6, NO_READS)
        .buffer("D", 13, NO_READS);
    for group in [["C", "D"], ["D", "C"]] {
        let plan = Plan(vec![
            Step::Unordered(["A", "B"].map(point).to_vec()),
            Step::Unordered(group.map(point).to_vec()),
        ]);
        let out = memory.analyze(&p, plan.clone(), &Values::new(), 4)?;
        assert_eq!(out.checked().plan(), &plan);
        assert_eq!(out.capacities(), [13, 6]);
        assert_eq!(out.reserved_bytes(), 19);
    }
    Ok(())
}

#[test]
fn work_backward_from_a_join_to_defer_a_small_input() -> Result<()> {
    let p: Problem = "domain={A[];B[];C[];D[]}
        read={A[]->C[];B[]->D[];C[]->D[]}"
        .parse()?;
    let memory = Memory::new()
        .buffer("A", 8, ["read"])
        .buffer("B", 3, ["read"])
        .buffer("C", 1, ["read"])
        .buffer("D", 5, NO_READS);
    let out = memory.schedule(&p, &Values::new(), 4)?;
    assert_eq!(out.peak_bytes(), 9);
    assert!(out.checked().guarantees(&"{C[]->B[]}".parse()?)?);
    Ok(())
}

#[test]
fn keep_the_baseline_when_greedy_defers_a_large_prerequisite() -> Result<()> {
    // C is cheaper to start but must stay live through A. Starting A first
    // permits its output to be released at B before C allocates anything.
    let p: Problem =
        "domain={A[];B[];C[];D[]}\nread={A[]->B[];C[]->D[]}\nwait={B[]->D[]}".parse()?;
    let memory = Memory::new().buffer("A", 10, ["read"]).buffer("C", 2, ["read"]);
    let out = memory.schedule(&p, &Values::new(), 4)?;
    assert_eq!(out.peak_bytes(), 10);
    Ok(())
}

#[test]
fn buffer_declarations_require_real_producers_and_required_reads() -> Result<()> {
    let p: Problem = "domain={A[];B[]}\nread={A[]->B[]}\nnear={A[]~B[]}".parse()?;
    let model = Memory::new().buffer("A", 1, ["read"]);
    for memory in [
        Memory::new().buffer("X", 1, ["read"]),
        Memory::new().buffer("A", 0, ["read"]),
        Memory::new().buffer("B", 1, ["read"]),
        Memory::new().buffer("A", 1, ["near"]),
        Memory::new().buffer("A", 1, ["missing"]),
        model.clone().buffer("A", 1, ["read"]),
    ] {
        assert!(matches!(
            memory.schedule(&p, &Values::new(), 2),
            Err(memory::Error::Icosa(Error::Invalid(_)))
        ));
    }
    let cycle: Problem = "domain={A[];B[]}\nread={A[]->B[];B[]->A[]}".parse()?;
    assert!(matches!(
        model.schedule(&cycle, &Values::new(), 2),
        Err(memory::Error::Icosa(Error::Cycle(path))) if path.len() == 2
    ));
    Ok(())
}

#[test]
fn resolve_buffer_expressions_for_each_plan() -> Result<()> {
    let (p, _, params) = stream()?;
    let n = Expr::var("N");
    let size = ((&n - 11).floor_div(2) + ((&n - 11) % 4) + 5).min(6).max(1) * 8;
    let model = Memory::new().buffer_expr("A", size, ["read"]).with_budget(48);
    for (count, bytes) in [(8, 32), (10, 48), (3, 8)] {
        let params = Values::from([("N".into(), count.into())]);
        assert_eq!(model.schedule(&p, &params, 20)?.capacities(), [bytes]);
    }
    let missing = Memory::new().buffer_expr("A", Expr::var("K"), NO_READS);
    let unknown = memory::Error::Icosa(Error::Missing("K".into()));
    assert_eq!(missing.schedule(&p, &params, 16).unwrap_err(), unknown);
    for bad in [&n - 8, &n - 9, &n * u64::MAX, n.clone().floor_div(0), &n % -2] {
        let model = Memory::new().buffer_expr("A", bad, NO_READS);
        assert!(matches!(
            model.schedule(&p, &params, 16),
            Err(memory::Error::Icosa(Error::Invalid(_)))
        ));
    }
    Ok(())
}

#[test]
fn enforce_reserved_capacity_even_when_peak_live_bytes_fit() -> Result<()> {
    let p: Problem = "domain={A[];B[];C[]}\nread={A[]->B[]}\norder={B[]->C[]}".parse()?;
    let params = Values::new();
    let model =
        Memory::new().buffer("A", 4, ["read"]).buffer("B", 4, NO_READS).buffer("C", 8, NO_READS);
    let out = model.clone().with_budget(12).schedule(&p, &params, 3)?;
    assert_eq!((out.peak_bytes(), out.reserved_bytes()), (8, 12));
    let capped = model.with_budget(8);
    let err = memory::Error::Budget { budget: 8, reserved: 12 };
    assert_eq!(
        err.to_string(),
        "smallest pool considered reserves 12 bytes, exceeding budget of 8"
    );
    assert_eq!(capped.schedule(&p, &params, 3).unwrap_err(), err);
    assert_eq!(capped.analyze(&p, out.checked().plan().clone(), &params, 3).unwrap_err(), err);
    assert_eq!(Memory::new().with_budget(0).schedule(&p, &params, 3)?.reserved_bytes(), 0);
    Ok(())
}

#[test]
fn a_hard_budget_can_favor_a_higher_peak_with_a_smaller_pool() -> Result<()> {
    let p: Problem = "domain={A[];B[];C[];D[]}\nread={A[]->B[];B[]->D[];C[]->D[]}".parse()?;
    let model = Memory::new()
        .buffer("A", 8, ["read"])
        .buffer("B", 3, ["read"])
        .buffer("C", 1, ["read"])
        .buffer("D", 5, NO_READS);
    let params = Values::new();
    let best_peak = model.schedule(&p, &params, 4)?;
    assert_eq!((best_peak.peak_bytes(), best_peak.reserved_bytes()), (11, 16));
    let capped = model.with_budget(12).schedule(&p, &params, 4)?;
    assert_eq!((capped.peak_bytes(), capped.reserved_bytes()), (12, 12));
    assert!(capped.checked().guarantees(&"{C[]->A[]}".parse()?)?);
    Ok(())
}

#[test]
fn checked_plans_keep_their_orders_and_bindings_across_memory_queries() -> Result<()> {
    let (problem, _, params) = stream()?;
    let plan = problem.linearize(&params, 16)?;
    drop(problem);
    let read = Memory::new().buffer_expr("A", Expr::var("N") * 8, ["read"]);
    let request = Request::default();
    let out = under(&request, || read.measure(&plan))?;
    assert_eq!(request.count(Work::Sample), 0);
    assert_eq!(out.peak_bytes(), 8 * 64);
    assert_eq!(out.checked().plan(), plan.plan());
    let scratch = Memory::new().buffer("A", 64, NO_READS);
    assert_eq!(scratch.measure(&plan)?.peak_bytes(), 64);
    assert_eq!(
        read.with_budget(64).measure(&plan).unwrap_err(),
        memory::Error::Budget { budget: 64, reserved: 512 }
    );
    assert_eq!(plan.into_plan(), *out.checked().plan());
    Ok(())
}

#[test]
fn unordered_producers_have_distinct_readers_and_no_order_between_siblings() -> Result<()> {
    let p: Problem = "domain={A[];B[];C[];D[]}\nread={A[]->C[];B[]->D[]}".parse()?;
    let plan = Plan(vec![
        Step::Unordered(["B", "A"].map(point).to_vec()),
        Step::Sequence(["C", "D"].map(point).to_vec()),
    ]);
    let checked = p.check_plan(plan, &Values::new(), 4)?;
    assert!(!checked.guarantees(&"{B[]->A[]}".parse()?)?);
    assert!(!checked.guarantees(&"{A[]->B[]}".parse()?)?);
    let memory =
        Memory::new().buffer("A", 10, ["read"]).buffer("B", 5, ["read"]).buffer("D", 10, NO_READS);
    let out = memory.measure(&checked)?;
    assert_eq!(out.peak_bytes(), 15);
    assert_eq!(out.assignments()[&point("D")], out.assignments()[&point("A")]);
    Ok(())
}
