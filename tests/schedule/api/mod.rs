mod affine;
mod decode;
mod partial;
mod rewrite;
mod time;

use icosa::optimization::{Optimum, Simplex};
use icosa::runtime::Request;
use icosa::{Error, Goals, Result, Rule, Values};
use icosa::{
    Problem, Solver,
    schedule::{AffineOptions, ConflictKind, Kind, SharedOptions},
};
use icosa::{Relation, Set};

fn timestamps(domain: Set, dependencies: Relation) -> Result<Relation> {
    Problem::from_dependencies(domain, dependencies)?.solve(&Solver::default())?.map()
}

#[test]
fn schedule_covers_isolated_instances_and_orders_only_in_domain_edges() -> Result<()> {
    let domain: Set = "[N] -> { A[i] : 0 <= i < N; B[] }".parse()?;
    let edges: Relation = "{ A[i] -> A[i-1] }".parse()?;
    let times = timestamps(domain.clone(), edges.clone())?;
    assert!(times.domain()?.is_equal(&domain)?);
    assert!(times.is_single_valued()? && times.is_injective()?);
    let required = edges.restrict(&domain, &domain)?;
    assert!(required.is_subset(&times.lex_less_than(&times)?)?);

    let named = Problem::new(domain, [icosa::Rule::before("previous", edges)])?;
    let expected = named.solve(&Solver::default())?.map()?;
    assert!(times.is_equal(&expected)?);
    Ok(())
}

#[test]
fn scope_shifted_rules_to_both_guarded_endpoints() -> Result<()> {
    let domain: Set = "{ A[i]:0<=i<=3; A[i]:2<=i<=5; B[i]:1<=i<=4; B[i]:3<=i<=7 }".parse()?;
    let guarded = domain.intersection(&"{ A[i]; B[i]:i!=3 }".parse()?)?;
    let read: Relation = "{ A[i]->B[i+2] }".parse()?;
    let p = Problem::new(
        guarded,
        [
            Rule::before("read", read.clone()),
            Rule::near("reuse", read.clone()),
            Rule::align("axis", read),
        ],
    )?;
    let expected: Relation =
        "{ A[0]->B[2]; A[2]->B[4]; A[3]->B[5]; A[4]->B[6]; A[5]->B[7] }".parse()?;
    for kind in [Kind::Before, Kind::Near, Kind::Align] {
        assert!(p.channel(kind).is_equal(&expected)?);
    }
    Ok(())
}

#[test]
fn pair_limits_count_overlapping_rules_separately() -> Result<()> {
    let problem: Problem = "domain={A[i]:0<=i<3}
        first={A[0]->A[1]; A[0]->A[2]}
        second={A[0]->A[2]; A[1]->A[2]}"
        .parse()?;
    let params = Values::new();
    let plan = problem.linearize(&params, 4)?.into_plan();
    for result in [problem.linearize(&params, 3), problem.check_plan(plan, &params, 3)] {
        assert!(matches!(result, Err(Error::Limit(icosa::runtime::Limit::Argument("points")))));
    }
    Ok(())
}

#[test]
fn schedule_preserves_validation_stalls_and_limits() -> Result<()> {
    let domain: Set = "{ A[i] : 0 <= i < 4 }".parse()?;
    let unknown = timestamps(domain.clone(), "{ A[i] -> B[i] }".parse()?).unwrap_err();
    assert_eq!(unknown.name(), "invalid_input");
    let cycle = "{ A[0] -> A[0] }".parse()?;
    assert_eq!(timestamps(domain.clone(), cycle), Err(Error::Stalled));
    let edges = "{ A[i] -> A[i+1] }".parse()?;
    let request = Request::new(Some(0), None);
    let limited = request.run(|| timestamps(domain, edges)).unwrap_err();
    assert_eq!(limited.name(), "limit");
    Ok(())
}

#[test]
fn grouped_and_flat_imports_share_types() -> Result<()> {
    let mut lp: icosa::optimization::Simplex = Simplex::new(1);
    lp.constrain(&[(-1).into(), 2.into()])?;
    let request: icosa::Request = Request::default();
    let result = request.run(|| lp.maximize(&[1.into()]))?;
    let two = icosa::optimization::Rational::from_integer(2.into());
    assert_eq!(result, Optimum::Finite { value: two.clone(), point: vec![two] });
    Ok(())
}

#[test]
fn every_named_solver_returns_a_checked_schedule() -> Result<()> {
    let problem: icosa::Problem = "domain={ A[i] : 0<=i<4 }
        next={ A[i] -> A[i+1] }"
        .parse()?;
    let required: icosa::Relation = problem.channel(Kind::Before);
    for name in ["shared", "pluto", "feautrier", "auto"] {
        let solver = Solver::named(name)?;
        assert_eq!(solver.name(), name);
        let s = problem.solve(&solver)?;
        assert!(s.map()?.domain()?.is_equal(problem.domain())? && s.map()?.is_injective()?);
        assert!(s.guarantees(&required)?);
        assert!(!s.guarantees(&required.reverse())?);
        assert!(!s.guarantees(&"{ A[0] -> A[0] }".parse()?)?);
        assert!(matches!(s.guarantees(&"{ A[3] -> A[4] }".parse()?), Err(Error::Invalid(_))));
        assert!(s.instantiate(&Values::new(), 8)?.guarantees(&required)?);
    }
    Ok(())
}

#[test]
fn solve_local_goals_match_scoped_rules_without_changing_the_problem() -> Result<()> {
    let domain: Set = "{ A[i]:0<=i<4; B[0] }".parse()?;
    let edges: Relation = "{ A[i]->A[i+1] }".parse()?;
    let near: Relation = "{ A[3]->B[0]; A[9]->B[0] }".parse()?;
    let align: Relation = "{ A[0]->B[0] }".parse()?;
    let p = Problem::from_dependencies(domain.clone(), edges.clone())?;
    let named = Problem::new(
        domain,
        [
            Rule::dependencies(edges),
            Rule::near("near", near.clone()),
            Rule::align("align", align.clone()),
        ],
    )?;
    let base = p.solve(&Solver::default())?.map()?;
    let priorities = Goals::new().tier([("near", 2)]).tier([("align", 1)]).tie_break(["B", "A"]);
    let local = priorities.clone().near(near).align(align);
    let affine = AffineOptions { goals: local.clone(), ..AffineOptions::default() };
    let other = AffineOptions { goals: priorities.clone(), ..AffineOptions::default() };
    let shared = SharedOptions { goals: local, ..SharedOptions::default() };
    let reference = SharedOptions { goals: priorities, ..SharedOptions::default() };
    for (solver, expected) in [
        (Solver::Pluto(affine.clone()), Solver::Pluto(other.clone())),
        (Solver::Feautrier(affine), Solver::Feautrier(other)),
        (Solver::Shared(shared), Solver::Shared(reference)),
    ] {
        let solution = p.solve(&solver)?;
        let expected = named.solve(&expected)?;
        assert!(solution.map()?.is_equal(&expected.map()?)?);
        assert_eq!(solution.bands()?, expected.bands()?);
        let plan = solution.instantiate(&Values::new(), 5)?;
        assert!(plan.guarantees(&p.channel(Kind::Before))?);
    }
    assert_eq!(p.rules().len(), 1);
    assert!(p.solve(&Solver::default())?.map()?.is_equal(&base)?);
    Ok(())
}

#[test]
fn solve_goals_validate_names_and_endpoints_on_each_domain() -> Result<()> {
    let mut solver = Solver::default();
    *solver.goals_mut() = Goals::new().near("{ A[] -> B[] }".parse()?);
    for text in ["domain={ A[] }", "domain={ A[]; B[] }\nnear={ A[] -> B[] }"] {
        let p: Problem = text.parse()?;
        assert_eq!(p.solve(&solver).err().unwrap().name(), "invalid_input");
    }
    let valid: Problem = "domain={ A[]; B[] }".parse()?;
    valid.solve(&solver)?;
    Ok(())
}

fn solvers(goals: &Goals) -> Result<[Solver; 3]> {
    let mut solvers =
        [Solver::named("pluto")?, Solver::named("feautrier")?, Solver::named("shared")?];
    for solver in &mut solvers {
        *solver.goals_mut() = goals.clone();
    }
    Ok(solvers)
}

#[test]
fn all_solvers_validate_the_same_goals_and_keep_required_reads() -> Result<()> {
    let problem: Problem = "domain=[N]->{ P[]:N=1; R[]:N=1 }\nread={ P[] -> R[] }".parse()?;
    let required = problem.channel(Kind::Before);
    let valid = Goals::new().lifetime([("read", 1)]).tie_break(["R", "P"]);
    for goals in [
        Goals::new().tie_break(["P", "P"]),
        Goals::new().tie_break(["unknown"]),
        Goals::new().near("{ P[] -> X[] }".parse()?),
        Goals::new().near("{ P[] -> R[] }".parse()?).lifetime([("read", 1)]),
        Goals::new().align("{ P[] -> R[] }".parse()?).parallel([("read", 1)]),
        Goals::new().tier([("read", 1)]),
        Goals::new().lifetime([("read", 0)]),
        Goals::new().lifetime([("read", 1)]).parallel([("read", 1)]),
    ] {
        for solver in solvers(&goals)? {
            assert_eq!(problem.solve(&solver).err().unwrap().name(), "invalid_input");
        }
    }
    for solver in solvers(&valid)? {
        let schedule = problem.solve(&solver)?;
        assert!(schedule.guarantees(&required)?);
        let params = Values::from([("N".into(), 1.into())]);
        assert!(schedule.instantiate(&params, 2)?.guarantees(&required)?);
    }
    Ok(())
}

#[test]
fn failure_classification_preserves_the_order_witness() -> Result<()> {
    let problem: Problem = "domain={ A[]; B[] }
        publish={ A[] -> B[] }"
        .parse()?;
    let reversed = problem.channel(Kind::Before).reverse();
    for (order, name) in [(Relation::default(), "unordered"), (reversed, "violation")] {
        let error = problem.check_order(&order).unwrap_err();
        assert_eq!(error.name(), name);
        assert!(
            matches!(error, Error::Violation(w) if w.rule == Some(icosa::Name::from("publish")))
        );
    }
    Ok(())
}

#[test]
fn conflict_kinds_agree_with_diagnoses_and_exclude_incomplete_searches() -> Result<()> {
    let cycle: Problem = "domain={ A[]; B[] }
        edges={ A[] -> B[]; B[] -> A[] }"
        .parse()?;
    let values = Values::new();
    let conflict = cycle.diagnose_cycle(&values, 2)?.unwrap();
    assert_eq!(conflict.kind(), ConflictKind::Cycle);
    let error = cycle.linearize(&values, 2).unwrap_err();
    assert_eq!(error.name(), "cycle");

    let stalled = cycle.solve(&Solver::default()).err().unwrap();
    assert_eq!(stalled.name(), "stalled");
    let limited = cycle.diagnose_cycle(&values, 1).unwrap_err();
    assert_eq!(limited.name(), "limit");

    let reverse: Problem = "domain={ A[i] : 0<=i<3 }
        previous={ A[i] -> A[i-1] }"
        .parse()?;
    reverse.linearize(&values, 3)?;
    let shared = SharedOptions::default();
    let family = reverse.diagnose_family(&shared)?.unwrap();
    assert_eq!(family.kind(), ConflictKind::Exhausted);
    let exhausted = reverse.solve(&Solver::Shared(shared)).err().unwrap();
    assert_eq!(exhausted.name(), "exhausted");
    Ok(())
}

#[test]
fn flat_and_wrapped_statements_can_share_a_clock() -> Result<()> {
    let p: Problem = "domain={Z[]; A[X[] -> Y[]]}".parse()?;
    let strategy = SharedOptions::default();
    let clock = crate::shared(&p, &strategy)?.clock().unwrap();
    p.check_clock(clock.clone())?;
    p.reschedule(&strategy, &clock)?;
    Ok(())
}

#[test]
fn strict_self_edge_is_an_order_violation() -> Result<()> {
    let p: Problem = "domain={A[]}\nrequired={A[]->A[]}".parse()?;
    let failure = p.check_order(&Relation::default()).unwrap_err();
    assert_eq!(failure.name(), "violation");
    Ok(())
}
