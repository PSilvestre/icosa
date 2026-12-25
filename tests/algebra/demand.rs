use super::{same, stops};
use icosa::{
    Error, Name, Relation, Request, Result, Set, Space, Values,
    algebra::{Demand, DemandStatus},
};
use std::collections::BTreeSet;

#[test]
fn symbolic_recurrence_across_spaces_reaches_the_boundary() -> Result<()> {
    let domains = "[N] -> { A[i] : 0<=i<=N; B[i] : 0<=i<=N; C[i] : 0<=i<=N }".parse()?;
    let reads = "{ A[i] -> B[i]; B[i] -> A[i-1]; B[i] -> C[i] : i%2=0 }".parse()?;
    let graph = Demand::new(&domains, &reads)?;
    let needed = graph.solve(&"[N] -> { A[N] }".parse()?, 10_000)?;
    assert!(needed.is_exact());
    let expected = "[N] -> { A[i] : 0<=i<=N; B[i] : 0<=i<=N; C[i] : 0<=i<=N and i%2=0 }";
    same(needed.points(), expected)?;
    let slice = graph.within(|s| s.name() != Name::from("B"))?;
    let local = slice.solve(&"[N] -> { A[N]; C[10] }".parse()?, 0)?;
    same(local.points(), "[N] -> { A[N] : N>=0; C[10] : N>=10 }")
}

#[test]
fn nested_returns_accelerate_spaces_reached_after_the_seed() -> Result<()> {
    let declared = "{ A[i]; B[i,j]; C[i,j] }".parse()?;
    let reads = "{ A[i] -> A[i+1]; A[i] -> B[i,0]; B[i,j] -> C[i,j];
                   C[i,j] -> B[i,j+1]; C[i,j] -> A[i] }"
        .parse()?;
    let graph = Demand::new(&declared, &reads)?;
    let needed = graph.solve(&"{ A[3] }".parse()?, 10_000)?;
    assert!(needed.is_exact());
    let expected = "{ A[i]:i>=3; B[i,j]:i>=3 and j>=0; C[i,j]:i>=3 and j>=0 }";
    same(needed.points(), expected)?;
    same(&needed.validate(&expected.parse()?, &reads)?, expected)
}

#[test]
fn a_capped_path_summary_still_allows_exact_propagation() -> Result<()> {
    // Composing both edges would multiply 257 pieces by 257, but the
    // reachable part of the cycle has just two points.
    let pairs = (0..257)
        .flat_map(|i| [format!("A[{i}] -> B[{i}]"), format!("B[{i}] -> A[{i}]")])
        .collect::<Vec<_>>()
        .join("; ");
    let graph = Demand::new(&"{ A[i]; B[i] }".parse()?, &format!("{{ {pairs} }}").parse()?)?;
    let needed = graph.solve(&"{ A[0] }".parse()?, 262_144)?;
    assert!(needed.is_exact());
    same(needed.points(), "{ A[0]; B[0] }")
}

#[test]
fn sparse_recurrent_reads_agree_with_concrete_traversal() -> Result<()> {
    let declared: Set = "{ Y[i]: 0<=i<10; A[i]: 0<=i<10 and i!=5;
                          B[i]: 0<=i<10; P[i]: 0<=i<7 }"
        .parse()?;
    let reads: Relation = "{ Y[i]->A[j]: i-1<=j<=i+1; A[i]->B[i-1]: i%2=0;
                             A[i]->A[i-2]; B[i]->A[i-1]; B[i]->P[floor(i/2)];
                             A[i]->P[i]: i%3=0 }"
        .parse()?;
    let graph = Demand::new(&declared, &reads)?;
    let values = Values::new();
    let pairs = reads.restrict(&declared, &declared)?.pairs(&values, 128)?;
    for i in 0..10 {
        let seeds: Set = format!("{{ Y[{i}] }}").parse()?;
        let mut expected = BTreeSet::from_iter(seeds.points(&values, 10)?);
        loop {
            let count = expected.len();
            for (a, b) in &pairs {
                if expected.contains(a) {
                    expected.insert(b.clone());
                }
            }
            if expected.len() == count {
                break;
            }
        }
        let needed = graph.solve(&seeds, 50_000)?;
        assert!(needed.is_exact());
        assert_eq!(BTreeSet::from_iter(needed.points().points(&values, 64)?), expected);
    }
    Ok(())
}

#[test]
fn local_budget_exhaustion_preserves_other_components_and_propagates_the_cover() -> Result<()> {
    let declared = "{ A[i]:0<=i<10; B[i]:0<=i<10; C[i]; D[i] }".parse()?;
    let reads = "{ A[i]->A[i-1]; A[i]->B[i]:i%2=0; D[i]->D[i+1] }".parse()?;
    let graph = Demand::new(&declared, &reads)?;
    let seeds = "{ A[3]; C[2] }".parse()?;
    let result = graph.solve(&seeds, 0)?;
    assert!(!result.is_exact());
    let status = |s: &str| result.status(&Space::tuple(s, 1).unwrap());
    assert_eq!(status("A")?, DemandStatus::Unknown);
    assert_eq!(status("B")?, DemandStatus::Cover);
    assert_eq!(status("C")?, DemandStatus::Exact);
    assert_eq!(status("D")?, DemandStatus::Empty);
    same(result.points(), "{ A[i]:0<=i<10; B[i]:0<=i<10 and i%2=0; C[2] }")?;
    let exact = graph.solve(&seeds, 10_000)?;
    assert!(exact.is_exact());
    assert!(exact.points().is_subset(result.points())?);
    assert!(
        reads.restrict(&declared, &declared)?.image(result.points())?.is_subset(result.points())?
    );
    Ok(())
}

#[test]
fn enclosing_request_errors_are_never_widened() -> Result<()> {
    let graph = Demand::new(&"{ A[i] : 0<=i<=30 }".parse()?, &"{ A[i] -> A[i-1] }".parse()?)?;
    let seeds = "{ A[30] }".parse()?;
    stops(0, || graph.solve(&seeds, 10_000));
    let cancelled = Request::default();
    cancelled.cancel();
    assert!(matches!(cancelled.run(|| graph.solve(&seeds, 0)), Err(Error::Cancelled)));
    Ok(())
}

#[test]
fn validating_a_box_restores_transitive_physical_reads_only_where_needed() -> Result<()> {
    let domain: Set = "{ A[i]:0<=i<5; B[i]:0<=i<5; C[i]:0<=i<5; Z[i]:0<=i<5 }".parse()?;
    let logical = "{ Z[i]->B[i]:i!=2; B[i]->A[i] }".parse()?;
    let seeds = "{ Z[1]; Z[3]; C[2] }".parse()?;
    let result = Demand::new(&domain, &logical)?.solve(&seeds, 1000)?;
    let physical = "{ Z[i]->B[i]:i!=2; Z[2]->B[4]; B[i]->A[i] }".parse()?;
    let safe = result.validate(result.points(), &physical)?;
    assert!(safe.is_equal(result.points())?);
    let boxed = result.boxed(|_, _| false)?;
    let restored = result.validate(&boxed, &physical)?;
    same(&restored, "{ A[i]:0<=i<5; B[i]:0<=i<5; C[2]; Z[i]:1<=i<=3 }")?;
    assert!(result.validate(&Set::default(), &physical).is_err());
    assert!(result.validate(&domain.union(&"{ A[9] }".parse()?), &physical).is_err());
    assert!(result.validate(&boxed, &"{ Z[i] -> U[i] }".parse()?).is_err());
    assert!(Demand::new(&domain, &"{ Z[i] -> A[i,1] }".parse()?).is_err());
    Ok(())
}

#[test]
fn an_empty_read_does_not_spread_uncertainty() -> Result<()> {
    let domains = "{ A[i]:0<=i<=1; B[i]:0<=i<=1; C[i]:0<=i<=1 }".parse()?;
    let reads = "{ A[i]->A[i-1]; A[1]->B[0]; B[1]->C[1] }".parse()?;
    let needed = Demand::new(&domains, &reads)?.solve(&"{ A[0]; C[0] }".parse()?, 0)?;
    assert_eq!(needed.status(&Space::tuple("C", 1)?)?, DemandStatus::Exact);
    Ok(())
}

#[test]
fn boxes_fill_demand_gaps_but_preserve_declared_holes() -> Result<()> {
    let declared: Set = "{ A[i,j] : 0<=i<=j<=8 and i!=3; B[t]; C[] }".parse()?;
    let seeds: Set = "{ A[1,2]; A[5,6]; B[t] : t>=3 and t%2=1 }".parse()?;
    let needed = Demand::new(&declared, &Relation::default())?.solve(&seeds, 10_000)?;
    let boxed = needed.boxed(|_, _| false)?;
    same(&boxed, "{ A[i,j] : 1<=i<=5 and 2<=j<=6 and i<=j and i!=3; B[t] : t>=3 }")?;
    let protected = needed.boxed(|space, i| space.name() == Name::from("A") && i == 1)?;
    same(&protected, "{ A[i,j] : 1<=i<=5 and i<=j<=8 and i!=3; B[t] : t>=3 }")
}

#[test]
fn boxes_follow_parameter_fibers_including_empty_and_unbounded_ones() -> Result<()> {
    let declared: Set = "[N] -> { A[i]; B[]; C[t] : t>=0 }".parse()?;
    let seeds: Set = "[N] -> {
        A[N] : N>=1; A[3*N] : N>=1; A[i] : N=0 and i<=0;
        B[] : N>3; C[1] : N=2
    }"
    .parse()?;
    let needed = Demand::new(&declared, &Relation::default())?.solve(&seeds, 10_000)?;
    let boxed = needed.boxed(|space, _| space.name() == Name::from("C"))?;
    assert_eq!(boxed.parameters(), declared.parameters());
    let expected = "[N] -> {
        A[i] : N>=1 and N<=i<=3*N; A[i] : N=0 and i<=0;
        B[] : N>3; C[t] : N=2 and t>=0
    }";
    same(&boxed, expected)
}
