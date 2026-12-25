use super::{form, names, points, same, stops};
use icosa::{
    Name, Relation, Result, Set, Values,
    algebra::{BasicPiece, Demand, Dim, Scope, Test},
};

#[test]
fn scoped_read_images_respect_both_endpoints_and_preserve_parameters() -> Result<()> {
    let domains: Set =
        "[N] -> { A[i] : 0<=i<N; A[]; B[j] : 0<=j<N and j!=2; C[] : false }".parse()?;
    let scope = Scope::new(&domains)?;
    let seeds: Set = "[L] -> { A[i] : i>=L; A[]; Missing[] }".parse()?;
    for text in [
        "[M] -> { A[i]->B[j] : i<=j<i+M; Missing[]->B[0]; A[]->Missing[]; A[]->C[] }",
        "[M] -> { A[i]->B[floor(i/2)] : i%3=1; A[]->B[M] }",
    ] {
        let pairs: Relation = text.parse()?;
        let clipped = scope.restrict(&pairs)?;
        assert!(clipped.is_equal(&pairs.restrict(&domains, &domains)?)?);
        assert_eq!(clipped.parameters(), names(["M", "N"]));
        let reached = scope.image(&pairs, &seeds)?;
        let expected = clipped.image(&seeds)?;
        assert!(reached.is_equal(&expected)?);
        assert_eq!(reached.parameters(), names(["L", "M", "N"]));
        assert!(reached.spaces().eq(expected.spaces()));
    }
    assert!(Scope::new(&"[N] -> { : N>=0 }".parse()?).is_err());
    Ok(())
}

#[test]
fn independent_local_witnesses_survive_partial_coverage() -> Result<()> {
    let domains: Set = "{ A[i] : 0<=i<20 and i%3=0; A[i] : 0<=i<20 and i%3=1; B[] }".parse()?;
    let pairs: Relation = "{ A[i]->B[] : 0<=i<20 and i%3=0; A[i]->B[] : i%2=0 }".parse()?;
    let expected: Relation = "{ A[i]->B[] : 0<=i<20 and (i%3=0 or i%6=4) }".parse()?;
    let clipped = Scope::new(&domains)?.restrict(&pairs)?;
    assert_eq!(clipped.pairs(&Values::new(), 20)?, expected.pairs(&Values::new(), 20)?);
    Ok(())
}

#[test]
fn common_guards_avoid_distributing_already_covered_branches() -> Result<()> {
    let domains = (0..257).map(|i| format!("A[{i}] : N>0")).collect::<Vec<_>>().join(";");
    let domains = format!("[N] -> {{ B[]; {domains} }}").parse()?;
    let edges = (0..257).map(|i| format!("A[{i}]->B[]")).collect::<Vec<_>>().join(";");
    let edges: Relation = format!("{{ {edges} }}").parse()?;
    let scope = Scope::new(&domains)?;
    stops(0, || scope.restrict(&edges));
    let clipped = scope.restrict(&edges)?;
    same(&scope.image(&edges, &domains)?, "[N] -> { B[] : N>0 }")?;
    let result = Demand::new(&domains, &edges)?.solve(&edges.domain()?, 0)?;
    same(result.points(), "[N] -> { A[i] : 0<=i<=256 and N>0; B[] : N>0 }")?;
    let expected: Relation = "[N] -> { A[i]->B[] : 0<=i<=256 and N>0 }".parse()?;
    for n in [0, 1] {
        let params = Values::from([("N".into(), n.into())]);
        assert_eq!(clipped.pairs(&params, 257)?, expected.pairs(&params, 257)?);
    }
    Ok(())
}

#[test]
fn ordinary_images_skip_covered_guard_products() -> Result<()> {
    let points = (0..257).map(|i| format!("A[{i}]")).collect::<Vec<_>>().join(";");
    let reads = (0..257).map(|i| format!("A[{i}]->B[{i}]")).collect::<Vec<_>>().join(";");
    let seeds: Set = format!("{{ {points} }}").parse()?;
    let edges: Relation = format!("{{ {reads} }}").parse()?;
    let reached = edges.range()?;
    assert!(edges.image(&seeds)?.is_equal(&reached)?);
    assert!(edges.preimage(&reached)?.is_equal(&seeds)?);
    assert!(edges.restrict_domain(&seeds)?.is_equal(&edges)?);
    assert!(edges.restrict_range(&reached)?.is_equal(&edges)?);
    Ok(())
}

#[test]
fn graphs_share_guards_but_keep_their_own_parameters() -> Result<()> {
    let domains = "[N] -> { A[i]: 0<=i<N; B[i]: 0<=i<N }".parse()?;
    let scope = Scope::new(&domains)?;
    let reads = "[M] -> { A[i]->B[i+M] }".parse()?;
    let graph = Demand::from_scope(&scope, &reads)?;
    let isolated = graph.within(|s| s.name() == Name::from("A"))?;
    let other = Demand::from_scope(&scope, &Relation::default())?;
    let seeds = "[L] -> { A[L] }".parse()?;
    let needed = graph.solve(&seeds, 0)?;
    same(needed.points(), "[L,M,N] -> { A[L]:0<=L<N; B[L+M]:0<=L<N and 0<=L+M<N }")?;
    let slice = isolated.solve(&seeds, 0)?;
    let separate = other.solve(&seeds, 0)?;
    assert!(slice.points().is_equal(separate.points())?);
    assert_eq!(slice.points().parameters(), names(["L", "M", "N"]));
    assert_eq!(separate.points().parameters(), names(["L", "N"]));
    assert!(Demand::from_scope(&scope, &"{ Missing[]->A[0] }".parse()?).is_err());
    Ok(())
}

/// Restrict both ends of `pairs` with a prepared scope and without one.
fn restrict(domain: &Set, pairs: &str) -> Result<[Relation; 2]> {
    let pairs: Relation = pairs.parse()?;
    Ok([Scope::new(domain)?.restrict(&pairs)?, pairs.restrict(domain, domain)?])
}

#[test]
fn a_rule_inside_the_union_of_its_branches_stays_one_clause() -> Result<()> {
    for (domain, pairs) in [
        ("{ A[i] : 0<=i<6; A[i] : 4<=i<10 }", "{ A[i] -> A[i+1] : 0<=i<9 }"),
        (
            "[N] -> { A[i] : 0<=i<N and i<=5; A[i] : 3<=i<N }",
            "[N] -> { A[i] -> A[j] : j=i and 0<=i<N }",
        ),
        // No axis alone separates these half-planes, but together they cover the plane.
        (
            "{ A[i,j] : i+j<=0; A[i,j] : i-j<=0; A[i,j] : i>=1 }",
            "{ A[i,j] -> A[j,i] : -9<=i<=9 and -9<=j<=9 }",
        ),
    ] {
        for clipped in restrict(&domain.parse()?, pairs)? {
            same(&clipped, pairs)?;
            assert_eq!(clipped.piece_count(), 1, "{clipped}");
        }
    }
    Ok(())
}

#[test]
fn scoped_rules_respect_holes_and_the_shared_local_of_all_branches() -> Result<()> {
    for (domain, pairs, expected) in [
        (
            "{ A[i] : 0<=i<4; A[i] : 6<=i<10 }",
            "{ A[i] -> A[i+1] : 0<=i<9 }",
            "{ A[i] -> A[i+1] : 0<=i<3 or 6<=i<9 }",
        ),
        // The branches share the window of q. What remains of each one reads q too.
        (
            "{ A[i] : exists (q : 0<=i-4q<=2 and q<=0); A[i] : exists (q : 0<=i-4q<=2 and q>=2) }",
            "{ A[i] -> A[i+1] : -8<=i<=12 }",
            "{ A[i] -> A[i+1] : -8<=i<=12 and i%4<=1 and (i<4 or i>=8) }",
        ),
        (
            "{ A[i] : exists (q : 0<=i-4q<=2 and q<=1); A[i] : exists (q : 0<=i-4q<=2 and q>=1) }",
            "{ A[i] -> A[j] : exists (q : i=2*q and j=i+4) and -8<=i<=12 }",
            "{ A[i] -> A[i+4] : -8<=i<=12 and i%2=0 }",
        ),
    ] {
        for clipped in restrict(&domain.parse()?, pairs)? {
            same(&clipped, expected)?;
        }
    }
    Ok(())
}

#[test]
fn locals_of_different_branches_stay_apart() -> Result<()> {
    let multiple = |k| BasicPiece {
        locals: vec![None],
        constraints: vec![(form(0, &[(Dim::Local(0), k), (Dim::Input(0), -1)]), Test::Equal)],
    };
    let domain = points(1, [multiple(6), multiple(10)])?;
    for clipped in restrict(&domain, "{ A[i] -> A[i+4] : 0<=i<=60 }")? {
        same(&clipped, "{ A[i] -> A[i+4] : 0<=i<=60 and (i%30=6 or i%30=20) }")?;
    }
    Ok(())
}
