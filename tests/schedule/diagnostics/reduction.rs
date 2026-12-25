use super::prove_cycle;
use crate::nm;
use icosa::schedule::CycleProof;
use icosa::{
    Problem, Request, Result, Solver, Values,
    schedule::{Case, Kind},
};

/// The problem of a proof after a round trip through a file.
fn reproducer(proof: &CycleProof) -> Result<Problem> {
    let case = Case::new(proof.problem()?, Solver::default(), &Request::default());
    Ok(Case::from_json(&case.to_json()?)?.problem)
}

#[test]
fn a_reproducer_keeps_only_the_necessary_pairs_of_one_rule() -> Result<()> {
    let problem: Problem = "params = [N]
        domain = A[i] : i >= N; B[]
        links = A[N] -> A[N+1]; A[N+1] -> A[N+2]; A[N+2] -> A[N]; A[i] -> B[]
        nearby = A[i] ~ A[i+1]"
        .parse()?;
    let binding = Values::from([(nm("N"), (-2).into())]);
    let proof = prove_cycle(&problem, &binding)?;
    let reduced = reproducer(&proof)?;
    assert_eq!(reduced.domain().parameters(), []);
    assert!(reduced.domain().is_equal(&"{ A[i] : -2 <= i <= 0 }".parse()?)?);
    let [rule] = reduced.rules() else { panic!("expected just links") };
    assert_eq!(rule.name(), nm("links"));
    assert_eq!(rule.kind(), Kind::Before);
    assert_eq!(rule.pairs().parameters(), []);
    let empty = Values::new();
    let cycle = reduced.diagnose_cycle(&empty, 3)?.unwrap();
    assert_eq!(cycle.witnesses().len(), 3);
    for pair in ["{ A[-2] -> A[-1] }", "{ A[-1] -> A[0] }", "{ A[0] -> A[-2] }"] {
        let remaining = rule.pairs().difference(&pair.parse()?)?;
        Problem::from_dependencies(reduced.domain().clone(), remaining)?.linearize(&empty, 3)?;
    }
    Ok(())
}

#[test]
fn reduction_preserves_wrapped_points_and_rule_names() -> Result<()> {
    let problem: Problem = "domain = { W[X[i] -> Y[j]]; Z[] }
        begin = { Z[] -> W[X[-3] -> Y[4]] }
        end = { W[X[i] -> Y[j]] -> Z[] }"
        .parse()?;
    let empty = Values::new();
    let proof = prove_cycle(&problem, &empty)?;
    let reduced = reproducer(&proof)?;
    let conflict = reduced.diagnose_cycle(&empty, 2)?.unwrap();
    assert_eq!(conflict.rules(), [nm("begin"), nm("end")]);
    let expected = "{ W[X[-3] -> Y[4]]; Z[] }".parse()?;
    assert!(reduced.domain().is_equal(&expected)?);
    Ok(())
}
