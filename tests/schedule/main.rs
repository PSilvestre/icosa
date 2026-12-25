mod api;
mod diagnostics;
mod execution;
mod incremental;
mod lifetimes;
mod lowering;
mod memory;
mod nested;
mod prepared;
mod progress;
mod replay;
mod stability;
mod storage;
mod workspace;

use icosa::schedule::{Clock, Plan, Step};
use icosa::{
    Error, Goals, Kind, LimitReason, Name, Pluto, Point, Problem, Relation, Request, Result,
    Schedule, SharedOptions, Solver, Values,
};
use std::fmt::Write;

fn nm(name: &str) -> Name {
    Name::from(name)
}

fn shared(problem: &Problem, options: &SharedOptions) -> Result<Schedule> {
    problem.solve(&Solver::Shared(options.clone()))
}

fn pluto(problem: &Problem, options: &Pluto) -> Result<Schedule> {
    problem.solve(&Solver::Pluto(options.clone()))
}

/// Parse a relation. A dash is the empty relation.
fn rel(text: &str) -> Result<Relation> {
    if text == "-" { Ok(Relation::default()) } else { text.parse() }
}

/// Return the answer and the request that produced it. Every smaller work limit
/// and a cancelled request must fail.
fn controlled<T: std::fmt::Debug>(operation: impl Fn() -> Result<T>) -> Result<(T, Request)> {
    let full = Request::default();
    let answer = full.run(&operation)?;
    for limit in (0..full.total()).rev().step_by(full.total().div_ceil(8).max(1)) {
        let short = Request::new(Some(limit), None).run(&operation);
        assert!(matches!(short, Err(Error::Limit(LimitReason::RequestWork))), "{limit} {short:?}");
    }
    let stopped = Request::default();
    stopped.cancel();
    assert!(matches!(stopped.run(&operation), Err(Error::Cancelled)));
    Ok((answer, full))
}

const PIPELINE: &str = include_str!("../../examples/pipeline.poly");
const DENSE: &str = "
domain    = [M] -> { F[m] : 0 <= m < M; B[m] : 0 <= m < M }
data      = [M] -> { F[m] -> B[m] }
progress  = [M] -> { F[j] -> B[m] : 0 <= j <= m + 2 }
retention = [M] -> { B[m] -> F[m + 3] }
pair      = [M] -> { F[j] ~! B[m] : j = m + 2 }
locality  = [M] -> { F[j] ~ B[m] : j = m + 2 }
";

fn forward(i: i32) -> Point {
    Point::new("F", [i])
}
fn backward() -> Point {
    Point::new("B", [0])
}

fn partition(seq: &[Point], mask: u32) -> Plan {
    let mut steps = Vec::new();
    let mut block = Vec::new();
    for (j, p) in seq.iter().enumerate() {
        block.push(p.clone());
        if j == 4 || mask & (1 << j) != 0 {
            steps.push(Step::Sequence(std::mem::take(&mut block)));
        }
    }
    Plan(steps)
}

#[test]
fn every_placement_and_partition() -> Result<()> {
    let problem: Problem = PIPELINE.parse()?;
    let mut accepted = 0;
    let mut aligned = 0;
    for i in 0..5 {
        let mut seq: Vec<_> = (0..4).map(forward).collect();
        seq.insert(i, backward());
        for mask in 0..16 {
            let checked = problem.check_plan(partition(&seq, mask), &Values::new(), 100);
            if i != 3 {
                assert!(matches!(checked, Err(Error::Violation { .. })));
                continue;
            }
            let checked = checked?;
            accepted += 1;
            let obs = checked.observations();
            assert_eq!(obs[&nm("pair")], obs[&nm("locality")]);
            assert_eq!(obs[&nm("pair")].pair, (forward(2), backward()));
            aligned += usize::from(obs[&nm("pair")].gap == 0);
        }
    }
    assert_eq!((accepted, aligned), (16, 8));
    Ok(())
}

#[test]
fn unordered_children() -> Result<()> {
    let p: Problem = PIPELINE.parse()?;
    let schedule = shared(&p, &SharedOptions::default())?;
    let mut steps = schedule.instantiate(&Values::new(), 100)?.plan().0.clone();
    assert_eq!(steps[2], Step::Sequence(vec![forward(2), backward()]));
    steps[2] = Step::Unordered(vec![forward(2), backward()]);
    assert!(matches!(p.check_plan(Plan(steps.clone()),&Values::new(),100),
        Err(Error::Violation{unordered:true,rule,..}) if rule==nm("progress")));
    let q: Problem = PIPELINE.replace("progress  =", "# progress =").parse()?;
    let checked = q.check_plan(Plan(steps.clone()), &Values::new(), 100)?;
    assert!(!checked.guarantees(&"{ F[2] -> B[0] }".parse()?)?);
    assert!(checked.guarantees(&"{ F[0] -> B[0] }".parse()?)?);
    assert!(checked.guarantees(&"{ F[4] -> B[0] }".parse()?).is_err());
    Ok(())
}

#[test]
fn coverage() -> Result<()> {
    let p: Problem = PIPELINE.parse()?;
    let schedule = shared(&p, &SharedOptions::default())?;
    let mut steps = schedule.instantiate(&Values::new(), 100)?.plan().0.clone();
    for events in [vec![forward(2)], vec![forward(2), backward(), backward()]] {
        steps[2] = Step::Sequence(events);
        assert!(matches!(
            p.check_plan(Plan(steps.clone()), &Values::new(), 100),
            Err(Error::Invalid(_))
        ));
    }
    Ok(())
}

#[test]
fn symbolic_pipeline_and_counterexample() -> Result<()> {
    let p: Problem = DENSE.parse()?;
    let schedule = shared(&p, &SharedOptions::default())?;
    assert_eq!(schedule.clock().unwrap().order, [(nm("F"), 0), (nm("B"), 2)]);
    let query: Relation = "{ B[m] -> F[m+3] : 0<=m<1000000 }".parse()?;
    assert!(schedule.guarantees(&query).is_err());
    let query = "[M] -> { B[m] -> F[m+3] : 0<=m and m+3<M }".parse()?;
    assert!(schedule.guarantees(&query)?);
    let params = Values::from([("M".into(), 4.into())]);
    let plan = schedule.instantiate(&params, 100)?;
    assert_eq!(plan.observations()[&nm("pair")].gap, 0);
    let mut bad = schedule.clock().unwrap();
    bad.order.reverse();
    let err = p.check_clock(bad).unwrap_err();
    let Error::Violation { rule, before, after, parameters, .. } = err else { panic!("{err}") };
    assert_eq!(rule, nm("progress"));
    assert_eq!(before.coordinates[0], &after.coordinates[0] + 2);
    assert!(parameters[&nm("M")] > before.coordinates[0]);
    Ok(())
}

#[test]
fn million_point_shift_is_symbolic() -> Result<()> {
    let p: Problem = "domain = { A[i] : 0 <= i < 1000000 }
    shift = { A[i] -> A[i+1] }"
        .parse()?;
    let schedule = shared(&p, &SharedOptions::default())?;
    assert!(schedule.guarantees(&"{ A[i] -> A[i+2] : 0<=i<999998 }".parse()?)?);
    assert!(matches!(schedule.instantiate(&Values::new(), 256), Err(Error::Limit(_))));
    Ok(())
}

#[test]
fn preference_weights_and_priorities_change_the_winner() -> Result<()> {
    let p: Problem = "domain = { A[i] : 0<=i<=3; B[0] }
    required = { A[0] -> B[0] }
    early = { A[0] ~ B[0]; A[0] ~ B[0] }
    late = { A[3] ~ B[0] }"
        .parse()?;
    for (early, late, expected) in [((0, 3), (0, 2), 0), ((0, 2), (0, 3), 3), ((0, 1), (1, 100), 0)]
    {
        let goals = Goals::new().weigh("early", early.0, early.1).weigh("late", late.0, late.1);
        let strategy = SharedOptions { goals, ..SharedOptions::default() };
        let checked = shared(&p, &strategy)?.instantiate(&Values::new(), 32)?;
        assert_eq!(checked.observations()[&nm("early")].gap, expected);
        assert!(checked.guarantees(p.rules()[0].pairs())?);
    }
    Ok(())
}

#[test]
fn weights_name_each_goal_once_and_only_in_shared_clocks() -> Result<()> {
    let p: Problem = "domain = { A[i] : 0<=i<=3; B[0] }
    near = { A[0] ~ B[0] }"
        .parse()?;
    let weighed = Goals::new().weigh("near", 0, 1);
    shared(&p, &SharedOptions { goals: weighed.clone(), ..SharedOptions::default() })?;
    let mixed = weighed.clone().tier([("near", 1)]);
    for goals in [weighed.clone().weigh("near", 0, 1), Goals::new().weigh("far", 0, 1), mixed] {
        let options = SharedOptions { goals, ..SharedOptions::default() };
        assert!(matches!(shared(&p, &options), Err(Error::Invalid(_))));
    }
    let affine = Pluto { goals: weighed, ..Pluto::default() };
    for solver in [Solver::Pluto(affine.clone()), Solver::Feautrier(affine.clone())] {
        assert!(matches!(p.solve(&solver), Err(Error::Invalid(_))));
    }
    assert!(matches!(p.solve(&Solver::Auto(affine)), Err(Error::Invalid(_))));
    Ok(())
}

#[test]
fn broadcast_without_proximity() -> Result<()> {
    let p: Problem = "domain = { P[m] : 0<=m<4; C[m,k] : 0<=m<4 and 0<=k<3 }
    data = { P[m] -> C[m,k] }
    align = { P[m] ~! C[m,k] }"
        .parse()?;
    assert_eq!(
        p.rules().iter().map(icosa::Rule::kind).collect::<Vec<_>>(),
        [Kind::Before, Kind::Align]
    );
    for rule in p.rules() {
        assert_eq!(rule.pairs().pairs(&Values::new(), 12)?.len(), 12);
    }
    let checked = shared(&p, &SharedOptions::default())?.instantiate(&Values::new(), 32)?;
    assert_eq!(checked.observations().len(), 1);
    assert_eq!(checked.observations()[&nm("align")].gap, 0);
    Ok(())
}

#[test]
fn finite_fallback_preserves_scope_and_names_cycles() -> Result<()> {
    let p: Problem = "domain = { A[i] : 0<=i<=3; B[i] : 2<=i<=5 }
    gist = { A[i]->A[i+1]; A[i]->B[i]; B[i]->A[i-4] }"
        .parse()?;
    assert!(matches!(shared(&p, &SharedOptions::default()), Err(Error::Exhausted)));
    let plan = p.linearize(&Values::new(), 32)?;
    assert!(plan.guarantees(p.rules()[0].pairs())?);
    let p: Problem = "domain = { F[3]; Mean[]; B[0] }
    read = { F[3] -> Mean[] }
    consume = { Mean[] -> B[0] }
    cap = { B[0] -> F[3] }"
        .parse()?;
    let Err(Error::Cycle(edges)) = p.linearize(&Values::new(), 32) else {
        panic!("expected cycle")
    };
    assert_eq!(edges.len(), 3);
    assert_eq!(edges[0].0, edges[2].2);
    let mut names = edges.iter().map(|e| e.1).collect::<Vec<_>>();
    names.sort_unstable();
    assert_eq!(names, ["cap", "consume", "read"].map(nm));
    Ok(())
}

#[test]
fn search_family_and_budget_are_explicit() -> Result<()> {
    let p: Problem = "domain = { A[i] : 0<=i<4 }
    reverse = { A[i]->A[i-1] }"
        .parse()?;
    let mut strategy = SharedOptions::default();
    assert!(matches!(shared(&p, &strategy), Err(Error::Exhausted)));
    strategy.coefficients.push(vec![-1]);
    assert_eq!(shared(&p, &strategy)?.clock().unwrap().coefficients, [-1]);
    strategy.budget = 0;
    assert!(matches!(shared(&p, &strategy), Err(Error::Limit(_))));
    assert!(p.check_clock(Clock { coefficients: vec![1], order: Vec::new() }).is_err());
    Ok(())
}

#[test]
fn reject_ambiguous_problems() {
    for input in [
        "domain={ A[] }\na={ A[] ~ B[] }",
        "domain={ A[]; A[i] }",
        "domain={ A[] }\na={ A[] ~ A[] }\na={ A[] ~! A[] }",
        "domain={ A[] }\na={ A[] ~ A[]; A[] -> A[] }",
        "domain={ A[i] : 0<=i<N }",
    ] {
        assert!(input.parse::<Problem>().is_err(), "{input}");
    }
}

#[test]
fn hard_offsets_are_propagated_before_search() -> Result<()> {
    let p: Problem = DENSE.parse()?;
    let schedule = shared(&p, &SharedOptions { budget: 1, ..SharedOptions::default() })?;
    assert_eq!(schedule.clock().unwrap().order[1], (nm("B"), 2));
    Ok(())
}

#[test]
fn transfer_waits_can_move_independently() -> Result<()> {
    let p: Problem = "domain={ P[]; Launch[]; Recv[]; Send[]; Free[]; C[]; Local[] }
    reads={ P[] -> Launch[]; Launch[] -> Recv[]; Recv[] -> C[]; Launch[] -> Send[]; P[] -> Local[] }
    lifetime={ Send[] -> Free[]; Local[] -> Free[] }"
        .parse()?;
    for waits in [["Send", "Recv"], ["Recv", "Send"]] {
        let events = ["P", "Launch", waits[0], waits[1], "C", "Local", "Free"]
            .map(|name| Point::new(name, Vec::<i32>::new()));
        let plan = Plan(vec![Step::Sequence(events.into())]);
        assert!(p.check_plan(plan, &Values::new(), 32)?.guarantees(p.rules()[1].pairs())?);
    }
    Ok(())
}

#[test]
fn long_chain_reaches_optimal_locality_in_one_check() -> Result<()> {
    let names = (0..1024).map(|i| format!("S{i}[t] : 0<=t<T")).collect::<Vec<_>>().join("; ");
    let edges =
        (0..1023).map(|i| format!("S{i}[t] -> S{}[t]", i + 1)).collect::<Vec<_>>().join("; ");
    let problem: Problem = format!(
        "domain=[T]->{{{names}}}\nchain=[T]->{{{edges}}}\nnear=[T]->{{S0[t] ~ S1023[t-3]}}"
    )
    .parse()?;
    let schedule = shared(&problem, &SharedOptions { budget: 1, ..SharedOptions::default() })?;
    let offsets: std::collections::BTreeMap<_, _> =
        schedule.clock().unwrap().order.into_iter().collect();
    assert_eq!(offsets[&nm("S1023")] - offsets[&nm("S0")], 3);
    Ok(())
}

#[test]
fn optimal_cost_matches_exhaustive_offsets() -> Result<()> {
    let p: Problem = "domain={ A[i]:0<=i<=4; B[i]:0<=i<=4; C[i]:0<=i<=4 }
        hard={A[i]->B[i]; B[i]->C[i+1]}
        group={A[2] ~ B[0];B[3] ~ C[2]}
        closer={C[0] ~ A[1]}
        pair={A[3] ~! C[0]}"
        .parse()?;
    for w in 1..=5 {
        let goals = Goals::new().weigh("group", 0, w).weigh("closer", 0, 2).weigh("pair", 0, 3);
        let strategy = SharedOptions { goals, ..SharedOptions::default() };
        let schedule = shared(&p, &strategy)?;
        let cost = |a: i64, b: i64, c: i64| {
            i64::from(w) * (a + 2 - b).abs().max((b + 1 - c).abs())
                + 2 * (c - a - 1).abs()
                + 3 * i64::from(a + 3 != c)
        };
        let mut optimum = i64::MAX;
        for a in 0..=4 {
            for b in a..=4 {
                for c in 0.max(b - 1)..=4 {
                    optimum = optimum.min(cost(a, b, c));
                }
            }
        }
        let t: std::collections::BTreeMap<_, _> =
            schedule.clock().unwrap().order.into_iter().collect();
        assert_eq!(cost(t[&nm("A")], t[&nm("B")], t[&nm("C")]), optimum);
    }
    Ok(())
}

#[test]
fn unbounded_preference_does_not_erase_lower_priorities() -> Result<()> {
    let p: Problem = "domain=[T]->{ A[t]:0<=t<T; B[0] }
    infinite=[T]->{A[t] ~ B[0]}
    finite={A[2] ~ B[0]}"
        .parse()?;
    let goals = Goals::new().weigh("infinite", 0, 1);
    let strategy = SharedOptions { goals, ..SharedOptions::default() };
    let schedule = shared(&p, &strategy)?;
    let checked = schedule.instantiate(&Values::from([("T".into(), 8.into())]), 32)?;
    assert_eq!(checked.observations()[&nm("finite")].gap, 0);
    Ok(())
}

#[test]
fn satisfied_preferences_do_not_consume_the_search_budget() -> Result<()> {
    let mut problem = String::from("domain={A[i]:0<=i<=1; B[0]}\nrequired={A[1]->B[0]}\n");
    for i in 0..128 {
        writeln!(problem, "good{i}={{A[1] ~ B[0]}}").unwrap();
    }
    problem.push_str("conflict={A[0] ~ B[0]}");
    let p: Problem = problem.parse()?;
    let schedule = shared(&p, &SharedOptions { budget: 16, ..SharedOptions::default() })?;
    let plan = schedule.instantiate(&Values::new(), 256)?;
    assert_eq!(plan.observations()[&nm("conflict")].gap, 1);
    Ok(())
}

#[test]
fn first_violation_follows_rule_then_tuple_order() -> Result<()> {
    let statements = (0..256).rev().map(|i| format!("S{i:03}")).collect::<Vec<_>>();
    let domain = statements.iter().map(|s| format!("{s}[0]")).collect::<Vec<_>>().join("; ");
    let pairs = statements
        .iter()
        .map(|s| format!("{s}[0] -> {s}[{}]", i32::from(s == "S000")))
        .collect::<Vec<_>>()
        .join("; ");
    let p: Problem =
        format!("domain = {{ {domain} }}\nz = {{ {pairs} }}\na = {{ S000[0] -> S000[0] }}")
            .parse()?;
    let clock = Clock {
        coefficients: vec![1],
        order: statements.iter().map(|name| (nm(name), 0)).collect(),
    };
    assert_eq!(
        p.check_clock(clock).unwrap_err(),
        Error::Violation {
            rule: "z".into(),
            before: Box::new(Point::new("S001", [0])),
            after: Box::new(Point::new("S001", [0])),
            parameters: Values::new(),
            unordered: false,
        }
    );
    Ok(())
}

#[test]
fn a_violation_binds_every_parameter_of_its_rule() -> Result<()> {
    let p: Problem = "domain = [N] -> { A[i] : 0<=i<N; B[i] : 0<=i<N; C[]; D[] }
        data = [N] -> { A[i] -> B[i]; C[] -> D[] }"
        .parse()?;
    let error = p.check_order(&"[N] -> { A[i] -> B[i] : 0<=i<N }".parse()?).unwrap_err();
    let Error::Violation { rule, before, after, parameters, unordered } = error else {
        panic!("expected a violation, got {error:?}")
    };
    assert_eq!((rule, unordered), (nm("data"), true));
    let pairs = p.rules()[0].pairs().pairs(&parameters, 32)?;
    assert!(pairs.contains(&(*before, *after)));
    assert!(parameters.contains_key(&nm("N")));
    Ok(())
}

#[test]
fn an_unknown_endpoint_names_its_statement_and_rule() -> Result<()> {
    let domain: icosa::Set = "{ A[i] : 0<=i<4; B[] }".parse()?;
    for (pairs, statement) in [("{ A[i] -> X[] }", "X"), ("{ B[i,j] -> A[i] }", "B")] {
        let rule = icosa::Rule::before("read", pairs.parse()?);
        let error = Problem::new(domain.clone(), [rule]).unwrap_err();
        assert!(matches!(error, Error::Invalid(_)));
        let text = error.to_string();
        assert!(text.contains("read") && text.contains(statement), "{text}");
    }
    Ok(())
}

#[test]
fn feautrier_rejects_preferences_that_it_would_ignore() -> Result<()> {
    let p: Problem = "domain = { A[i] : 0<=i<4; B[] }
        next = { A[i] -> A[i+1] }"
        .parse()?;
    let near = Goals::new().near("{ A[3] -> B[] }".parse()?);
    let options = |goals: &Goals| Pluto { goals: goals.clone(), ..Pluto::default() };
    assert!(matches!(p.solve(&Solver::Feautrier(options(&near))), Err(Error::Invalid(_))));
    p.solve(&Solver::Auto(options(&near)))?;
    p.solve(&Solver::Feautrier(options(&near.tier([("near", 1)]))))?;
    Ok(())
}

#[test]
fn wide_distances_cancel_before_clipping_to_the_offset_box() -> Result<()> {
    for distance in ["9223372036854775807", "1208925819614629174706176"] {
        let problem: Problem =
            format!("domain={{A[{distance}];B[0]}}\nnear={{A[{distance}] ~ B[0]}}").parse()?;
        let schedule = shared(&problem, &SharedOptions::default())?;
        let offsets: std::collections::BTreeMap<_, _> =
            schedule.clock().unwrap().order.into_iter().collect();
        assert_eq!(offsets[&nm("B")] - offsets[&nm("A")], 4);
    }
    Ok(())
}
