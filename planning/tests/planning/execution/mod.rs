mod guided;
mod objective_oracle;
mod objectives;
mod symbolic_goals;
mod timed;
use crate::{nm, shared};
use icosa::{
    Error, Expr, Goals, Int, Point, Problem, Result, Schedule, Values, schedule::SharedOptions,
};
use icosa_planning::memory::Memory;
use icosa_planning::objectives::{
    Assessment, Candidate, Cost, Machine, Metric, Objectives, Ranking, RankingFile, Source, Tier,
};
use icosa_planning::retention::Cut;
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
fn run(text: &str) -> Result<String> {
    let file = RankingFile::from_json(text)?;
    let request = file.request();
    file.run(&request)
}

fn rank(input: &Value) -> Result<Value> {
    Ok(serde_json::from_str(&run(&input.to_string())?).unwrap())
}

fn serial(context: &icosa::Set, limit: usize, slots: Option<Memory>) -> Objectives {
    Objectives {
        context: context.clone(),
        machine: Machine::Serial { limit, costs: [].into(), slots },
        storage: None,
        tiers: vec![],
    }
}

/// Rank a whole family by its goals, after the tiers of `model`.
fn search(mut model: Objectives, problem: &Problem, family: &SharedOptions) -> Result<Ranking> {
    model.tiers.extend(Tier::goals(problem, family, Metric::Work)?);
    let source = Source::Family(family.clone());
    model.rank(problem, &[Candidate { name: "all".into(), source }])
}

fn slot_tiers() -> Vec<Tier> {
    let tier = |metric| Tier::Independent(Cost::Metric(metric));
    vec![tier(Metric::SlotPeak), tier(Metric::SlotReserved)]
}

fn slot_search(
    context: &icosa::Set,
    memory: Memory,
    problem: &Problem,
    family: &SharedOptions,
) -> Result<Ranking> {
    let mut model = serial(context, 8, Some(memory));
    model.tiers = slot_tiers();
    search(model, problem, family)
}

fn slots(found: &Assessment) -> [&Int; 2] {
    [Metric::SlotPeak, Metric::SlotReserved].map(|metric| found.worst(&metric).unwrap())
}

fn gap(found: &Assessment, rule: &str) -> u128 {
    found.serial.as_ref().unwrap().gaps[&nm(rule)].cost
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
    let model = || {
        let mut model = serial(&context, 32, None);
        let costs = [(nm("Token"), 3)].into();
        model.machine = Machine::Serial { limit: 32, costs, slots: None };
        model
    };
    let ranking = search(model(), &problem, &strategy)?;
    let best = ranking.best().unwrap();
    assert_eq!(best.worst(&Metric::Gap("near".into())), Some(&Int::from(1)));
    assert_eq!(gap(best, "near"), 0);

    let forced = format!("{TOKENS}\nstart={{Send[0]->Token[0,0]}}").parse()?;
    let ranking = search(model(), &forced, &strategy)?;
    let summary = ranking.best().unwrap().serial.as_ref().unwrap();
    let gap = &summary.gaps[&nm("near")];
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
    let ranking = search(serial(&context, 8, None), &problem, &strategy)?;
    let best = ranking.best().unwrap();
    assert_eq!(best.worst(&Metric::Miss("align".into())), Some(&Int::ZERO));
    let gap = &best.serial.as_ref().unwrap().gaps[&nm("near")];
    assert_eq!(gap.cost, 0);
    assert_eq!(gap.parameters[&nm("N")], 1.into());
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
    for (weight, near, other) in [(1, 0, 3), (2, 4, 0)] {
        let goals = Goals::new().tier([("near", 1), ("other", weight)]).tie_break(["B", "C"]);
        let strategy = SharedOptions { goals, max_offset: 0, ..SharedOptions::default() };
        let mut model = serial(&context, 8, None);
        let costs = [(nm("B"), 4), (nm("C"), 3)].into();
        model.machine = Machine::Serial { limit: 8, costs, slots: None };
        let ranking = search(model, &problem, &strategy)?;
        let best = ranking.best().unwrap();
        assert_eq!((gap(best, "near"), gap(best, "other")), (near, other));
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
    let run = |memory| slot_search(&context, memory, &problem, &strategy);
    let mut plain = serial(&context, 8, None);
    plain.tiers = slot_tiers();
    assert!(matches!(search(plain, &problem, &strategy), Err(Error::Invalid(_))));
    let empty = run(Memory::new().with_budget(0))?;
    assert_eq!(slots(empty.best().unwrap()), [&Int::ZERO; 2]);
    assert!(empty.winner.is_some());

    // B reuses A's 8-byte slot and stays live while C needs another 2 bytes.
    let memory =
        Memory::new().buffer("A", 8, NO_READS).buffer("B", 1, ["read"]).buffer("C", 2, NO_READS);
    let free = run(memory.clone())?;
    assert_eq!(slots(free.best().unwrap()), [&Int::from(8), &Int::from(10)]);
    let capped = run(memory.with_budget(8))?;
    assert!(capped.winner.is_none());
    let violation = &capped.best().unwrap().violations[0];
    assert_eq!((violation.pool, violation.capacity), (None, 8));
    assert_eq!((&violation.bytes, &violation.cut), (&Int::from(10), &Cut::Ordinal(2)));
    Ok(())
}

// Adjacent producers close the gap but keep both outputs live.
#[test]
fn slot_bytes_count_only_in_declared_tiers_and_budgets() -> Result<()> {
    let problem: Problem = "domain={A[];B[];C[];D[]}
        u={A[]->C[]}
        v={B[]->D[]}
        near={A[]~B[]}"
        .parse()?;
    let candidate = |name: &str, map: &str| -> Result<_> {
        Ok(Candidate { name: name.into(), source: Source::ScheduleMap(map.parse()?) })
    };
    let candidates = [
        candidate("apart", "{A[]->[0];C[]->[1];B[]->[2];D[]->[3]}")?,
        candidate("adjacent", "{A[]->[0];B[]->[1];C[]->[2];D[]->[3]}")?,
    ];
    let context = "{[]}".parse()?;
    let work = Tier::Worst(Cost::Metric(Metric::Work("near".into())));
    let rank = |slots: Option<Memory>, mut tiers: Vec<Tier>| {
        tiers.push(work.clone());
        Objectives { tiers, ..serial(&context, 8, slots) }.rank(&problem, &candidates)
    };
    let memory = Memory::new().buffer("A", 1, ["u"]).buffer("B", 1, ["v"]);
    for slots in [None, Some(memory.clone())] {
        assert_eq!(rank(slots, vec![])?.winner.as_deref(), Some("adjacent"));
    }
    let tiered = rank(Some(memory.clone()), slot_tiers())?;
    assert_eq!(tiered.winner.as_deref(), Some("apart"));

    let over = rank(Some(memory.with_budget(0)), vec![])?;
    assert_eq!(over.winner, None);
    assert_eq!(over.best().unwrap().name, "apart");
    let excess: Vec<_> = over.candidates.iter().map(|c| c.excess.clone()).collect();
    assert_eq!(excess, [Int::from(1), Int::from(2)]);
    assert!(over.candidates.iter().all(|c| c.violations.len() == 1));
    Ok(())
}

#[test]
fn a_family_is_searched_for_slots_before_goals() -> Result<()> {
    let problem: Problem = "domain={A[];B[];C[];D[]}
        use_a={A[]->C[]}
        use_b={B[]->D[]}
        near={A[]~B[]}"
        .parse()?;
    let context = "{[]}".parse()?;
    let strategy =
        SharedOptions { coefficients: vec![vec![]], max_offset: 0, ..SharedOptions::default() };
    let plain = search(serial(&context, 8, None), &problem, &strategy)?;
    assert_eq!(gap(plain.best().unwrap(), "near"), 0);
    let memory = Memory::new().buffer("A", 4, ["use_a"]).buffer("B", 4, ["use_b"]);
    let planned = slot_search(&context, memory, &problem, &strategy)?;
    let best = planned.best().unwrap();
    assert_eq!(slots(best), [&Int::from(4); 2]);
    assert_eq!(gap(best, "near"), 1);
    Ok(())
}

#[test]
fn affine_search_enforces_pool_capacity_and_minimizes_live_bytes()
-> std::result::Result<(), icosa_planning::memory::Error> {
    let model = Memory::new().buffer("P", 128, ["read"]);
    let context = "{[]}".parse()?;
    let strategy = SharedOptions { max_offset: 3, ..SharedOptions::default() };
    let p: Problem = STREAM.parse()?;
    let baseline = shared(&p, &strategy)?.instantiate(&Values::new(), 8)?;
    assert_eq!(model.analyze(&p, baseline.plan().clone(), &Values::new(), 8)?.peak_bytes(), 512);
    let run = |problem: &Problem, budget| {
        slot_search(&context, model.clone().with_budget(budget), problem, &strategy)
    };
    for budget in [128, 512] {
        let ranking = run(&p, budget)?;
        let best = ranking.best().unwrap();
        assert_eq!(ranking.winner.as_ref(), Some(&best.name));
        assert_eq!(slots(best), [&Int::from(128); 2]);
        let schedule = Schedule::from_map(p.clone(), &best.schedule_map)?;
        let checked = schedule.instantiate(&Values::new(), 8)?;
        let actual = model.analyze(&p, checked.plan().clone(), &Values::new(), 8)?;
        assert_eq!((actual.peak_bytes(), actual.reserved_bytes()), (128, 128));
    }
    let forced = format!("{STREAM}\nforce={{P[3]->R[0]}}").parse()?;
    for (problem, budget, reserved) in [(&p, 127, 128), (&forced, 128, 512)] {
        let ranking = run(problem, budget)?;
        assert_eq!(ranking.winner, None);
        assert_eq!(ranking.best().unwrap().violations[0].bytes, Int::from(reserved));
    }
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
    let free = slot_search(&context, model.clone(), &p, &strategy)?;
    let best = free.best().unwrap();
    assert_eq!(slots(best)[0], &Int::from(32));
    let schedule = Schedule::from_map(p.clone(), &best.schedule_map)?;
    schedule.instantiate(&Values::from([("N".into(), 3.into())]), 8)?;
    let tight = model.with_budget(31);
    let over = slot_search(&context, tight.clone(), &p, &strategy)?;
    assert_eq!(over.winner, None);
    let violation = &over.best().unwrap().violations[0];
    assert_eq!(violation.bytes, Int::from(32));
    assert_eq!(violation.parameters[&nm("N")], 2.into());
    let strategy = SharedOptions { budget: 1, ..strategy };
    assert!(matches!(slot_search(&context, tight, &p, &strategy), Err(Error::Limit(_))));
    Ok(())
}

#[test]
fn a_context_must_be_finite_and_give_every_parameter() -> Result<()> {
    let p: Problem = TOKENS.parse()?;
    let strategy = SharedOptions { max_offset: 2, ..SharedOptions::default() };
    for context in
        ["{[]}", "{[i]:i=1}", "[N]->{[]:N>0}", "[N]->{[]:N<0 and N>0}", "[N]->{[]:1<=N<=9}"]
    {
        assert!(search(serial(&context.parse()?, 8, None), &p, &strategy).is_err());
    }
    search(serial(&"[N]->{[]:N=1}".parse()?, 8, None), &p, &strategy)?;
    Ok(())
}
