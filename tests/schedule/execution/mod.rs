mod guided;
mod objective_oracle;
mod objectives;
mod symbolic_goals;
mod timed;
use crate::{nm, shared};
use icosa::schedule::memory::Memory;
use icosa::schedule::objectives::rank_json;
use icosa::schedule::objectives::{Layout, Machine, Objectives};
use icosa::{Error, Expr, Goals, Point, Problem, Request, Result, SharedOptions, Values, Work};
use serde_json::{Value, json};

/// A pipeline with resources, storage and two candidates.
const PIPELINE: &str = include_str!("../../data/objectives/pipeline.json");

fn problem(source: &str) -> Value {
    let problem: Problem = source.parse().unwrap();
    json!({"domain":problem.domain(),"rules":problem.rules()})
}
fn solver(name: &str, ties: &[&str]) -> Value {
    let mut s = icosa::Solver::named(name).unwrap();
    *s.goals_mut() = Goals::new().tie_break(ties.iter().copied());
    json!({"solve":s})
}
fn rank(input: &Value) -> Result<Value> {
    Ok(serde_json::from_str(&rank_json(&input.to_string())?).unwrap())
}

fn serial(context: &icosa::Set, limit: usize, layout: Layout) -> Objectives {
    Objectives {
        machine: Machine::Serial,
        layout,
        context: context.clone(),
        limit,
        costs: [].into(),
        tiers: vec![],
    }
}
const TOKENS: &str = "domain=[N]->{Send[0]; Token[0,i]:0<=i<N; Wait[1]}
    chain={Token[0,i]->Token[0,i+1]}
    order={Send[0]->Wait[1]}
    near={Send[0]~Wait[1]}";

#[test]
fn a_single_tick_can_hide_a_whole_loop() -> Result<()> {
    let context = "[N]->{[]: 1<=N<=4}".parse()?;
    let strategy =
        SharedOptions { coefficients: vec![vec![1, 0]], max_offset: 0, ..SharedOptions::default() };
    let problem: Problem = TOKENS.parse()?;
    let params = Values::from([(nm("N"), 4.into())]);
    let ordinary = shared(&problem, &strategy)?.instantiate(&params, 32)?;
    assert_eq!(ordinary.observations()[&nm("near")].gap, 1);
    assert_eq!(ordinary.plan().0[0].points()[0], Point::new("Send", [0]));
    let mut model = serial(&context, 32, Layout::None);
    model.costs.insert(nm("Token"), 3);
    let result = model.best(&problem, &strategy, None)?;
    let plan = result.schedule.instantiate(&params, 32)?;
    assert_eq!(plan.observations()[&nm("near")].gap, 1);
    assert_eq!(plan.plan().0[0].points()[4], Point::new("Send", [0]));
    assert_eq!(result.summary.gaps[&nm("near")].cost, 0);

    let forced = format!("{TOKENS}\nstart={{Send[0]->Token[0,0]}}").parse()?;
    let result = model.best(&forced, &strategy, None)?;
    let gap = &result.summary.gaps[&nm("near")];
    assert_eq!(gap.cost, 12);
    assert_eq!(gap.parameters, params);
    assert_eq!(gap.pair, (Point::new("Send", [0]), Point::new("Wait", [1])));
    Ok(())
}

#[test]
fn aligned_statements_share_a_tick_and_keep_the_first_zero_gap() -> Result<()> {
    let problem: Problem = "domain=[N]->{A[0];B[1]}
        align={A[0]~!B[1]}
        near={A[0]~B[1]}"
        .parse()?;
    let context = "[N]->{[]:1<=N<=2}".parse()?;
    let strategy = SharedOptions {
        coefficients: vec![vec![1], vec![0]],
        max_offset: 0,
        ..SharedOptions::default()
    };
    let result = serial(&context, 8, Layout::None).best(&problem, &strategy, None)?;
    let gap = &result.summary.gaps[&nm("near")];
    assert_eq!(gap.cost, 0);
    assert_eq!(gap.parameters[&nm("N")], 1.into());
    let plan = result.schedule.instantiate(&gap.parameters, 8)?;
    assert_eq!(plan.plan().0.len(), 1);
    Ok(())
}

#[test]
fn weighted_work_trades_off_named_rules_and_charges_mirrors_once() -> Result<()> {
    let problem: Problem = "domain={A[];B[];C[]}
        order={A[]->B[];A[]->C[]}
        near={C[]~A[];A[]~C[]}
        other={B[]~A[]}"
        .parse()?;
    let context = "{[]}".parse()?;
    let mut execution = serial(&context, 4, Layout::None);
    execution.costs = [(nm("B"), 4), (nm("C"), 3)].into();
    for (weight, near, other) in [(1, 0, 3), (2, 4, 0)] {
        let goals = Goals::new().tier([("near", 1), ("other", weight)]).tie_break(["B", "C"]);
        let strategy = SharedOptions { goals, max_offset: 0, ..SharedOptions::default() };
        let result = execution.best(&problem, &strategy, None)?;
        assert_eq!(result.summary.gaps[&nm("near")].cost, near);
        assert_eq!(result.summary.gaps[&nm("other")].cost, other);
    }
    Ok(())
}

const STREAM: &str = "domain={P[i]:0<=i<4;R[i]:0<=i<4}
    read={P[i]->R[i]}
    late={P[3]~!R[0]}";

#[test]
fn omitted_slots_differ_from_zero_and_budgets_include_idle_capacity() -> Result<()> {
    const NO_READS: [&str; 0] = [];
    let problem: Problem = "domain={A[];B[];C[]}
        first={A[]->B[]}
        read={B[]->C[]}"
        .parse()?;
    let context = "{[]}".parse()?;
    let strategy = SharedOptions { max_offset: 0, ..SharedOptions::default() };
    let plain = serial(&context, 4, Layout::None).best(&problem, &strategy, None)?;
    assert!(plain.summary.slots.is_none());
    let run = |memory| serial(&context, 4, Layout::Slots(memory)).best(&problem, &strategy, None);
    let empty = run(Memory::new())?.summary.slots.unwrap();
    assert_eq!((empty.peak_bytes, empty.reserved_bytes), (0, 0));

    // B reuses A's 8-byte slot and stays live while C needs another 2 bytes.
    let memory =
        Memory::new().buffer("A", 8, NO_READS).buffer("B", 1, ["read"]).buffer("C", 2, NO_READS);
    let slots = run(memory.clone())?.summary.slots.unwrap();
    assert_eq!((slots.peak_bytes, slots.reserved_bytes), (8, 10));
    assert!(matches!(
        run(memory.with_budget(8)),
        Err(Error::MemoryBudget { budget: 8, reserved: 10 })
    ));
    Ok(())
}

// Adjacent producers close the gap but keep both outputs live.
#[test]
fn slot_bytes_are_minimized_before_goal_tiers() -> Result<()> {
    let problem: Problem = "domain={A[];B[];C[];D[]}
        use_a={A[]->C[]}
        use_b={B[]->D[]}
        near={A[]~B[]}"
        .parse()?;
    let context = "{[]}".parse()?;
    let strategy =
        SharedOptions { coefficients: vec![vec![]], max_offset: 0, ..SharedOptions::default() };
    let plain = serial(&context, 8, Layout::None).best(&problem, &strategy, None)?;
    assert_eq!(plain.summary.gaps[&nm("near")].cost, 0);
    let memory = Memory::new().buffer("A", 4, ["use_a"]).buffer("B", 4, ["use_b"]);
    let planned = serial(&context, 8, Layout::Slots(memory)).best(&problem, &strategy, None)?;
    let slots = planned.summary.slots.unwrap();
    assert_eq!((slots.peak_bytes, slots.reserved_bytes), (4, 4));
    assert_eq!(planned.summary.gaps[&nm("near")].cost, 1);
    Ok(())
}

#[test]
fn affine_search_enforces_pool_capacity_and_minimizes_live_bytes() -> Result<()> {
    let model = Memory::new().buffer("P", 128, ["read"]);
    let context = "{[]}".parse()?;
    let strategy = SharedOptions { max_offset: 3, ..SharedOptions::default() };
    let p: Problem = STREAM.parse()?;
    let baseline = shared(&p, &strategy)?.instantiate(&Values::new(), 8)?;
    assert_eq!(model.analyze(&p, baseline.plan().clone(), &Values::new(), 8)?.peak_bytes(), 512);
    let run = |budget| serial(&context, 8, Layout::Slots(model.clone().with_budget(budget)));
    for budget in [128, 512] {
        let result = run(budget).best(&p, &strategy, None)?;
        let slots = result.summary.slots.unwrap();
        assert_eq!((slots.peak_bytes, slots.reserved_bytes), (128, 128));
        let checked = result.schedule.instantiate(&Values::new(), 8)?;
        let actual = model.analyze(&p, checked.plan().clone(), &Values::new(), 8)?;
        assert_eq!(actual.peak_bytes(), slots.peak_bytes);
        assert_eq!(actual.reserved_bytes(), slots.reserved_bytes);
    }
    assert!(matches!(
        run(127).best(&p, &strategy, None),
        Err(Error::MemoryBudget { reserved: 128, .. })
    ));
    let forced = format!("{STREAM}\nforce={{P[3]->R[0]}}").parse()?;
    assert!(matches!(
        run(128).best(&forced, &strategy, None),
        Err(Error::MemoryBudget { reserved: 512, .. })
    ));
    Ok(())
}

#[test]
fn a_budget_must_hold_for_every_binding_and_legality_even_outside_it() -> Result<()> {
    let p: Problem = "domain=[N]->{P[i]:0<=i<N;R[i]:0<=i<N}
        read={P[i]->R[i]}
        later=[N]->{P[2]->R[0]:N>=3}"
        .parse()?;
    let model = Memory::new().buffer_expr("P", Expr::var("N") * 8, ["read"]);
    let context = "[N]->{[]:1<=N<=2}".parse()?;
    let strategy = SharedOptions { max_offset: 2, ..SharedOptions::default() };
    let answer = serial(&context, 8, Layout::Slots(model.clone())).best(&p, &strategy, None)?;
    assert_eq!(answer.summary.slots.unwrap().peak_bytes, 32);
    answer.schedule.instantiate(&Values::from([("N".into(), 3.into())]), 8)?;
    let insufficient = serial(&context, 8, Layout::Slots(model.with_budget(31)));
    assert!(matches!(
        insufficient.best(&p, &strategy, None),
        Err(Error::MemoryBudget { reserved: 32, .. })
    ));
    let strategy = SharedOptions { budget: 1, ..strategy };
    assert!(matches!(insufficient.best(&p, &strategy, None), Err(Error::Limit(_))));
    Ok(())
}

#[test]
fn bounded_search_refuses_incomplete_contexts_and_counts_normalized_candidates() -> Result<()> {
    let p: Problem = TOKENS.parse()?;
    let strategy = SharedOptions { max_offset: 2, ..SharedOptions::default() };

    for context in
        ["{[]}", "{[i]:i=1}", "[N]->{[]:N>0}", "[N]->{[]:N<0 and N>0}", "[N]->{[]:1<=N<=9}"]
    {
        assert!(serial(&context.parse()?, 8, Layout::None).best(&p, &strategy, None).is_err());
    }
    let request = Request::default();
    let context = "[N]->{[]:N=1}".parse()?;
    request.run(|| serial(&context, 8, Layout::None).best(&p, &strategy, None))?;
    assert_eq!(request.count(Work::Feasibility), (27 - 8) * 6);
    Ok(())
}

#[test]
fn best_keeps_one_incumbent_as_the_family_grows() -> Result<()> {
    let problem: Problem = "domain={A[i]:0<=i<8}".parse()?;
    let model = serial(&"{[]}".parse()?, 8, Layout::None);
    let run = |n| {
        let request = Request::default();
        let family = SharedOptions { coefficients: vec![vec![1]; n], ..Default::default() };
        let result = request.run(|| model.best(&problem, &family, None))?;
        Ok::<_, Error>((result.schedule.map()?, request.peak_workspace_bytes(), request.total()))
    };
    let (clock, space, work) = run(1)?;
    let (again, peak, more) = run(64)?;
    assert_eq!(again, clock);
    assert_eq!(peak, space);
    assert!(space > 0 && more > work);
    Ok(())
}
