use super::{BUDGET, prove_cycle};
use crate::nm;
use icosa::schedule::CycleAnalysis;
use icosa::schedule::explain::Explanation;
use icosa::{
    Context, Error, Kind, LimitReason, Name, Problem, Relation, Request, Result, Rule, Values,
};

#[test]
fn each_tile_follows_its_items_and_precedes_the_next_eight() -> Result<()> {
    let problem: Problem = "domain=[N]->{ Item[i]:0<=i<8*N; Tile[j]:0<=j<N }
        gather={ Item[i]->Tile[j]:8*j<=i<8*j+8 }
        resume={ Tile[j]->Item[i]:8*j+8<=i<8*j+16 }
        advance={ Item[i]->Item[i+1] }
        align={ Tile[j] ~! Item[8*j] }
        near={ Item[i+1] ~ Item[i] }"
        .parse()?;
    let request = Request::default();
    let (result, report) =
        Explanation::run(&request, || problem.analyze_cycle(&Values::new(), BUDGET));
    assert_eq!(result?, CycleAnalysis::Acyclic);
    assert_eq!(report.solver, None);
    assert_eq!(report.attempts.len(), 0);
    Ok(())
}

#[test]
fn a_partial_binding_can_expose_a_five_step_return() -> Result<()> {
    let problem: Problem = "domain=[S,E]->{ A[i]:S<=i<=E; Sink[] }
        next={ A[i]->A[i+1] }
        wrap=[S,E]->{ A[E]->A[S]:E=S+4 }
        drain={ A[i]->Sink[] }
        hint={ Sink[] ~ A[i] }"
        .parse()?;
    let mut fixed = Values::from([(nm("S"), 3.into())]);
    let proof = prove_cycle(&problem, &fixed)?;
    fixed.insert(nm("E"), 7.into());
    assert_eq!(proof.witnesses().len(), 5);
    assert!(proof.witnesses().iter().all(|edge| edge.parameters == fixed));
    assert!(problem.diagnose_cycle(&fixed, 16)?.is_some());
    fixed.insert(nm("E"), 8.into());
    assert_eq!(problem.analyze_cycle(&fixed, BUDGET)?, CycleAnalysis::Acyclic);
    Ok(())
}

#[test]
fn one_binding_closes_the_walk_on_an_unbounded_domain() -> Result<()> {
    let problem: Problem = "domain=[N,K,U]->{ A[i]:i>=K; B[i]:i>=K }
        copy={ A[i]->B[i] }
        back=[N,K]->{ B[N]->A[N]: N=K+2 and K>9223372036854775807 }"
        .parse()?;
    let fixed = Values::from([(nm("U"), (-7).into())]);
    let proof = prove_cycle(&problem, &fixed)?;
    let [a, b] = proof.witnesses() else { panic!("expected two steps") };
    assert_eq!(a.before, b.after);
    assert_eq!(a.after, b.before);
    assert_eq!(a.parameters, b.parameters);
    let params = &a.parameters;
    assert_eq!(params[&nm("U")], (-7).into());
    assert!(params[&nm("K")] > i64::MAX.into());
    assert_eq!(params[&nm("N")], &params[&nm("K")] + 2);
    assert_eq!(a.before.coordinates[0], params[&nm("N")]);
    Ok(())
}

#[test]
fn statement_cycles_and_incompatible_guards_are_not_proofs() -> Result<()> {
    for text in [
        "domain={ A[i] }\nnext={ A[i]->A[i+1] }",
        "domain={ A[i]; B[i] }\ncopy={A[i]->B[i]}\nstep={B[i]->A[i+1]}",
        "domain=[N]->{ A[]; B[] }
        out=[N]->{ A[]->B[]: N=0 }
        back=[N]->{ B[]->A[]: N=1 }",
        "domain={ A[0]; B[] }
        out={ A[0]->B[] }
        outside={ B[]->A[1] }
        hint={ B[] ~ A[0] }
        align={ B[] ~! A[0] }",
    ] {
        let p: Problem = text.parse()?;
        assert_eq!(p.analyze_cycle(&Values::new(), 256)?, CycleAnalysis::Acyclic, "{text}");
    }
    Ok(())
}

#[test]
fn repeated_steps_have_independent_existential_variables() -> Result<()> {
    let p: Problem = "domain={ A[i]: 0<=i<=6 }
        step={ A[i]->A[i+3]: exists(q: 0<=i-3*q<=1) }
        wrap={ A[6]->A[0] }"
        .parse()?;
    let empty = Values::new();
    let proof = prove_cycle(&p, &empty)?;
    assert_eq!(proof.witnesses().len(), 3);
    let edges = p.channel(Kind::Before).pairs(&empty, 16)?;
    for witness in proof.witnesses() {
        assert!(edges.contains(&(witness.before.clone(), witness.after.clone())));
    }
    Ok(())
}

#[test]
fn a_local_budget_is_distinct_from_interruption_and_invalid_input() -> Result<()> {
    let p: Problem = include_str!("../../data/join_cycle.poly").parse()?;
    let empty = Values::new();
    assert_eq!(p.analyze_cycle(&empty, 0)?, CycleAnalysis::Inconclusive);
    let req = Request::new(Some(0), None);
    assert_eq!(
        req.run(|| p.analyze_cycle(&empty, BUDGET)),
        Err(Error::Limit(LimitReason::RequestWork))
    );
    let req = Request::default();
    req.cancel();
    assert_eq!(req.run(|| p.analyze_cycle(&empty, BUDGET)), Err(Error::Cancelled));
    let unknown = Values::from([(nm("typo"), 0.into())]);
    assert!(matches!(p.analyze_cycle(&unknown, BUDGET), Err(Error::Invalid(_))));
    Ok(())
}

#[test]
fn overlapping_domains_preserve_a_four_step_return() -> Result<()> {
    let problem: Problem = "domain={ A[i]:0<=i<=5; A[i]:0<=i<=6; A[i]:0<=i<=7 }
        next={ A[i]->A[i+1] }
        back={ A[3]->A[0] }"
        .parse()?;
    let empty = Values::new();
    let CycleAnalysis::Cycle(proof) = problem.analyze_cycle(&empty, BUDGET)? else {
        panic!("missing four-step return")
    };
    assert_eq!(proof.witnesses().len(), 4);
    let reduced = proof.problem()?;
    assert!(reduced.diagnose_cycle(&empty, 4)?.is_some());
    Ok(())
}

#[test]
fn many_short_walks_leave_allowance_for_a_ranking() -> Result<()> {
    let steps: Vec<_> = (1..=16).map(|d| format!("A[i]->A[i+{d}]")).collect();
    let problem: Problem =
        format!("domain=[N]->{{ A[i]:0<=i<=N }}\nnext={{ {} }}", steps.join("; ")).parse()?;
    assert_eq!(problem.analyze_cycle(&Values::new(), BUDGET)?, CycleAnalysis::Acyclic);
    Ok(())
}

#[test]
fn a_short_return_wins_over_a_longer_cycle_in_the_same_rule() -> Result<()> {
    let p: Problem = "domain={ A[i]:0<=i<=5; B[]; C[] }
        hard={ A[i]->A[i+1]; A[4]->A[0]; A[5]->B[]; B[]->C[]; C[]->A[5] }"
        .parse()?;
    let proof = prove_cycle(&p, &Values::new())?;
    assert_eq!(proof.witnesses().len(), 3);
    assert!(proof.problem()?.domain().is_equal(&"{ A[5]; B[]; C[] }".parse()?)?);
    Ok(())
}

#[test]
fn diagnostic_allowance_is_relative_and_does_not_reset_or_poison_a_request() -> Result<()> {
    let hint: Relation = "{A[]->B[]}".parse()?;
    let problem = Problem::new(
        "{A[];B[]}".parse()?,
        (0..96).map(|id| Rule::near(Name::number(id), hint.clone())),
    )?;
    let req = Request::new(Some(64), None);
    let params = Values::new();
    let pool = Context::new(if cfg!(feature = "parallel") { 2 } else { 1 })?;
    req.run(|| {
        pool.run(|| {
            assert_eq!(problem.analyze_cycle(&params, BUDGET)?, CycleAnalysis::Acyclic);
            let before = req.total();
            assert!(before > 0);
            assert_eq!(problem.analyze_cycle(&params, 1)?, CycleAnalysis::Inconclusive);
            assert_eq!(req.total(), before + 1);
            assert_eq!(problem.analyze_cycle(&params, BUDGET)?, CycleAnalysis::Acyclic);
            assert_eq!(req.total(), 2 * before + 1);
            Ok(())
        })
    })?;
    let outer = Request::new(Some(1), None);
    assert_eq!(
        outer.run(|| problem.analyze_cycle(&params, 1)),
        Err(Error::Limit(LimitReason::RequestWork))
    );
    assert_eq!(outer.total(), 1);
    Ok(())
}
