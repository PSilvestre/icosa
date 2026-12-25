use super::{grid, same, stops};
use icosa::{Name, Point, Relation, Result, Set, Space, Values, algebra::Closure};
use std::collections::BTreeSet;

fn named(space: &Space, names: &[&str]) -> bool {
    names.iter().any(|&n| space.name() == Name::from(n))
}

/// The least budget that answers `query`, at most `ceiling`, and the answer.
fn smallest<T>(ceiling: usize, query: impl Fn(usize) -> Result<Option<T>>) -> Result<(usize, T)> {
    for budget in 0..=ceiling {
        if let Some(answer) = query(budget)? {
            return Ok((budget, answer));
        }
    }
    panic!("no answer within {ceiling}")
}

/// Every pair that a path of the finite relation joins, found edge by edge.
fn walked(edges: &Relation, values: &Values) -> Result<BTreeSet<(Point, Point)>> {
    let edges = edges.pairs(values, 4096)?;
    let mut reached: BTreeSet<_> = edges.iter().cloned().collect();
    let mut frontier = edges.clone();
    while !frontier.is_empty() {
        let mut fresh = Vec::new();
        for (start, middle) in &frontier {
            for (_, end) in edges.iter().filter(|(from, _)| from == middle) {
                let pair = (start.clone(), end.clone());
                if reached.insert(pair.clone()) {
                    fresh.push(pair);
                }
            }
        }
        frontier = fresh;
    }
    Ok(reached)
}

fn matches_walks(paths: &Relation, edges: &Relation, values: &Values) -> Result<()> {
    let found: BTreeSet<_> = paths.pairs(values, 4096)?.into_iter().collect();
    assert!(found == walked(edges, values)?, "{edges} at {values:?}");
    Ok(())
}

fn exact(edges: &str, expected: &str) -> Result<()> {
    let closure = Closure::compute(&edges.parse()?, 4096)?;
    assert!(closure.is_exact(), "{edges}");
    same(closure.relation(), expected)
}

#[test]
fn translations_check_all_intermediate_edges() -> Result<()> {
    exact("[N,p]->{A[i]->A[i+1]:0<=i<N}", "[N,p]->{A[i]->A[j]:0<=i<j<=N}")?;
    exact("{A[i]->A[i+2]:0<=i<=8}", "{A[i]->A[j]:0<=i<j<=10 and (j-i)%2=0}")?;
    exact("{A[i]->A[i+1]:i!=3}", "{A[i]->A[j]:i<j<=3;A[i]->A[j]:3<i<j}")?;
    exact("{A[i,j]->A[i-1,j+2]: i>=1}", "{A[i,j]->A[k,l]:0<=k<i and l=j+2*(i-k)}")
}

#[test]
fn alternating_spaces_and_branching_paths() -> Result<()> {
    exact(
        "{A[i]->B[i]; B[i]->A[i+1]}",
        "{A[i]->A[j]:j>i;A[i]->B[j]:j>=i;B[i]->A[j]:j>i;B[i]->B[j]:j>i}",
    )?;
    exact(
        "{A[]->B[];A[]->C[]; B[]->A[]}",
        "{A[]->A[];A[]->B[];A[]->C[];B[]->A[];B[]->B[];B[]->C[]}",
    )
}

#[test]
fn uniform_steps_reach_every_point_of_their_cone() -> Result<()> {
    let steps = |shifts: &[String], guard: &str| -> Result<Relation> {
        let step = |shift: &String| format!("S[t,x]->S[t+1,{shift}]: 0<=t<N and 0<=x<N{guard}");
        let steps: Vec<_> = shifts.iter().map(step).collect();
        format!("[N]->{{ {} }}", steps.join("; ")).parse()
    };
    for k in 2..=8 {
        let shifts: Vec<_> = (0..k).map(|i| format!("x+{i}")).collect();
        for edges in [
            steps(&shifts, "")?,
            steps(&shifts, "")?.restrict_range(&"[N]->{S[t,x]:0<=t<N and 0<=x<N}".parse()?)?,
        ] {
            let paths = Closure::try_exact(&edges, 4096)?.expect("a closed form");
            for n in 1..=4 {
                matches_walks(&paths, &edges, &Values::from([("N".into(), n.into())]))?;
            }
        }
    }
    Ok(())
}

#[test]
fn a_stencil_reaches_a_growing_diamond_inside_its_grid() -> Result<()> {
    let ends = ["x,y", "x-1,y", "x+1,y", "x,y-1", "x,y+1"];
    let steps = ends.map(|end| format!("S[t,x,y]->S[t+1,{end}]"));
    let edges: Relation = format!("{{ {} }}", steps.join("; ")).parse()?;
    let grid = "[N]->{ S[t,x,y] : 0<=t<N and 0<=x<N and 0<=y<N }".parse()?;
    let edges = edges.restrict(&grid, &grid)?;
    let paths = Closure::try_exact(&edges, 4096)?.expect("a closed form");
    for n in 1..=3 {
        matches_walks(&paths, &edges, &Values::from([("N".into(), n.into())]))?;
    }
    Ok(())
}

#[test]
fn steps_that_miss_points_of_their_cone_keep_the_gaps() -> Result<()> {
    for text in [
        // The second step starts in one part of the domain only.
        "{ S[t,x]->S[t+1,x]: 0<=t<8 and 0<=x<10; S[t,x]->S[t+1,x+1]: 0<=t<8 and 5<=x<10 }",
        // A hole in the domain.
        "{ S[t,x]->S[t+1,x]: 0<=t<8 and 0<=x<10 and x!=4;
           S[t,x]->S[t+1,x+1]: 0<=t<8 and 0<=x<10 and x!=4 }",
        // Every step keeps the parity of x + t.
        "{ S[t,x]->S[t+1,x-1]: 0<=t<8 and 0<=x<10; S[t,x]->S[t+1,x+1]: 0<=t<8 and 0<=x<10 }",
    ] {
        let edges: Relation = text.parse()?;
        let paths = Closure::try_exact(&edges, 1 << 20)?.expect("a finite search");
        matches_walks(&paths, &edges, &Values::new())?;
    }
    // No path moves by one, although the cone of 2 and 3 holds it.
    let edges: Relation = "[N]->{ A[i]->A[i+2]: 0<=i<N; A[i]->A[i+3]: 1<=i<N }".parse()?;
    if let Some(paths) = Closure::try_exact(&edges, 256)? {
        for n in 1..=8 {
            matches_walks(&paths, &edges, &Values::from([("N".into(), n.into())]))?;
        }
    }
    Ok(())
}

#[test]
fn an_exhausted_search_gives_a_cover_of_every_path() -> Result<()> {
    let edges: Relation = "{[i]->[2*i]:i>0}".parse()?;
    for budget in [0, 2] {
        let cover = Closure::compute(&edges, budget)?;
        assert!(!cover.is_exact());
        for k in 1..=4 {
            assert!(edges.power(k)?.is_subset(cover.relation())?);
        }
        assert!("{[1]->[6]}".parse::<Relation>()?.is_subset(cover.relation())?);
        assert!(!cover.relation().has_fixed_point()?, "every edge increases");
    }
    let turning: Relation = "{[i]->[-2*i]:i!=0}".parse()?;
    let cover = Closure::compute(&turning, 16)?;
    assert!(!cover.is_exact());
    for k in 1..=4 {
        assert!(turning.power(k)?.is_subset(cover.relation())?);
    }
    stops(0, || Closure::compute(&turning, 16));
    Ok(())
}

/// The lengths of all positive paths to each target, from a step counter beside each point.
fn path_lengths(edges: &Relation, budget: usize) -> Result<Relation> {
    let points = edges.domain()?.union(&edges.range()?);
    let counter: Set = "{ [k] : k >= 0 }".parse()?;
    // The point and the counter of each pair [point -> counter].
    let point = points.identity()?.range_product(&points.product(&counter)?)?.reverse();
    let count = counter.product(&points)?.range_product(&counter.identity()?)?.reverse();
    let stepped = point.then(edges)?.range_product(&count.then(&"{ [k] -> [k+1] }".parse()?)?)?;
    let paths = Closure::try_exact(&stepped, budget)?.expect("a sufficient budget");
    paths.image(&points.product(&"{ [0] }".parse()?)?.wrap()?)?.unwrap()
}

#[test]
fn lengths_count_positive_edges_and_repetitions() -> Result<()> {
    let stride: Relation = "[N,P]->{A[i]->A[i+2]:0<=i<=N}".parse()?;
    assert_eq!(stride.power(4)?.parameters(), ["N", "P"].map(Name::from));
    same(&stride.power(4)?, "[N,P]->{A[i]->A[i+8]:0<=i<=N-6}")?;
    assert!(stride.power(0).is_err());
    same(&path_lengths(&stride, 16)?, "[N,P]->{A[j]->[k]:1<=k and 2*k<=j<=N+2}")?;
    let cycle: Relation = "{A[]->B[]; B[]->A[]}".parse()?;
    same(&path_lengths(&cycle, 128)?, "{A[]->[k]:k>=1; B[]->[k]:k>=1}")
}

#[test]
fn symbolic_powers_preserve_lengths_and_endpoint_spaces() -> Result<()> {
    for text in [
        "{ }",
        "{A[]->A[]}",
        "{A[]->B[]; B[]->A[]}",
        "[k,p]->{A[i]->A[i+1]:0<=i<k and i!=3}",
        "{[A[i]->C[]]->B[i,0]; B[i,0]->D[i]; [A[i]->C[]]->D[i]}",
    ] {
        let edges: Relation = text.parse()?;
        let result = edges.powers(4096)?;
        assert!(result.is_exact(), "{text}");
        let labelled = result.relation();
        assert_eq!(labelled.parameters(), edges.parameters());
        let reach = Closure::compute(&edges, 4096)?;
        assert!(reach.is_exact());
        assert!(labelled.range()?.unwrap()?.is_equal(reach.relation())?);
        for k in 1..=6 {
            let pairs = labelled.image(&format!("{{[{k}]}}").parse()?)?.unwrap()?;
            assert!(pairs.is_equal(&edges.power(k)?)?, "{text} at length {k}");
        }
    }
    let stride: Relation = "[N]->{A[i]->A[i+2]:0<=i<N}".parse()?;
    let paths = stride.powers(1)?;
    assert!(paths.is_exact());
    same(paths.relation(), "[N]->{[k]->[A[i]->A[i+2*k]]:k>=1 and i>=0 and i+2*k-2<N}")
}

#[test]
fn symbolic_power_covers_keep_positive_lengths_and_propagate_limits() -> Result<()> {
    let edges: Relation = "{A[i]->A[2*i]:i>=1}".parse()?;
    for budget in [0, 1] {
        let bound = edges.powers(budget)?;
        assert!(!bound.is_exact());
        let paths = bound.relation();
        assert!(paths.domain()?.is_subset(&"{[k]:k>=1}".parse()?)?);
        for k in 1..=4 {
            let possible = paths.image(&format!("{{[{k}]}}").parse()?)?.unwrap()?;
            assert!(edges.power(k)?.is_subset(&possible)?);
        }
    }
    let empty = Relation::default().powers(0)?;
    assert!(empty.is_exact() && empty.relation().is_empty()?);
    stops(0, || edges.powers(1));
    Ok(())
}

fn checked_closure<T: PartialEq>(
    graph: &Relation,
    budget: usize,
    expected: &BTreeSet<[T; 2]>,
) -> Result<Relation> {
    assert_eq!(Closure::try_has_cycle(graph, budget)?, Some(expected.iter().any(|[a, b]| a == b)));
    Ok(Closure::try_exact(graph, budget)?.expect("bounded graph"))
}

#[test]
fn all_three_node_graphs_match_positive_paths() -> Result<()> {
    let pairs = |r: &Relation| -> Result<BTreeSet<_>> {
        Ok(r.pairs(&Values::new(), 9)?.into_iter().map(|(a, b)| [a.space, b.space]).collect())
    };
    for mask in 1..512 {
        let links = (0..9)
            .filter(|k| mask & (1 << k) != 0)
            .map(|k| format!("S{}[]->S{}[]", k / 3, k % 3))
            .collect::<Vec<_>>();
        let graph: Relation = format!("{{{}}}", links.join(";")).parse()?;
        let edges = pairs(&graph)?;
        let mut reached = edges.clone();
        let mut paths = edges.clone();
        for k in 2..=3 {
            let extend = |[a, b]: &[Space; 2]| {
                let onward = edges.iter().filter(move |[c, _]| b == c);
                onward.map(|[_, d]| [a.clone(), d.clone()]).collect::<Vec<_>>()
            };
            let next: BTreeSet<_> = paths.iter().flat_map(extend).collect();
            assert_eq!(pairs(&graph.power(k)?)?, next);
            reached.extend(next.iter().cloned());
            paths = next;
        }
        let result = Closure::compute(&graph, 36)?;
        assert!(result.is_exact());
        assert_eq!(pairs(result.relation())?, reached);
        let bounded = checked_closure(&graph, 36, &reached)?;
        assert_eq!(pairs(&bounded)?, reached);
    }
    Ok(())
}

#[test]
fn a_branching_finite_relation_reaches_a_fixed_point() -> Result<()> {
    exact("{A[i]->A[i+1]:0<=i<6; A[i]->A[i+2]:0<=i<5}", "{A[i]->A[j]:0<=i<j<=6}")
}

fn bounded(edges: &str, expected: &str, budget: usize) -> Result<()> {
    let paths = Closure::try_exact(&edges.parse()?, budget)?;
    same(&paths.expect(edges), expected)
}

#[test]
fn accelerated_branches_can_interleave_and_switch_guards() -> Result<()> {
    bounded(
        "[N]->{A[i]->A[i+1]:0<=i<N; A[i]->A[i+2]:0<=i<N-1}",
        "[N]->{A[i]->A[j]:0<=i<j<=N}",
        64,
    )?;
    bounded(
        "{A[i,j]->A[i+1,j]:0<=i and 0<=j; A[i,j]->A[i,j+1]:0<=i and 0<=j}",
        "{A[i,j]->A[k,l]:0<=i<=k and 0<=j<=l and i+j<k+l}",
        128,
    )?;
    bounded(
        "{A[i]->A[i+1]:i<2;A[i]->A[i+1]:i>=3;A[1]->A[4]}",
        "{A[i]->A[j]:i<j<=2; A[i]->A[j]:3<=i<j; A[i]->A[j]:i<=1 and j>=4}",
        128,
    )
}

#[test]
fn closure_keeps_parameters_fixed_and_counts_only_positive_paths() -> Result<()> {
    bounded("[N,P]->{A[i,7]->A[i-1,7]:1<=i<=N}", "[N,P]->{A[i,7]->A[j,7]:0<=j<i<=N}", 1)?;
    bounded("[n]->{A[]->B[]:n>0; B[]->A[]:n<0}", "[n]->{A[]->B[]:n>0; B[]->A[]:n<0}", 16)?;
    bounded(
        "{A[i]->B[i]; B[i]->A[i+1]}",
        "{A[i]->A[j]:j>i; A[i]->B[j]:j>=i; B[i]->A[j]:j>i; B[i]->B[j]:j>i}",
        128,
    )?;
    bounded("{A[i]->A[i+1]:i%3!=2}", "{A[i]->A[j]:i<j and floor(i/3)=floor(j/3)}", 64)
}

#[test]
fn cycle_witnesses_keep_tuple_identity_and_one_parameter_valuation() -> Result<()> {
    for (text, expected) in [
        ("[N]->{A[i]->B[i]:N>0; B[j]->A[j]:N<=0}", false),
        ("[N]->{A[i]->B[i]:N>0; B[j]->A[j+N-1] : N<=1}", true),
        ("{A[i]->B[i]; B[j]->A[j+1]}", false),
        ("{[A[i]->B[j]]->C[i,j]; C[i,j]->[A[i]->D[j]]}", false),
        ("{[A[i]->B[j]]->C[i,j]; C[i,j]->[A[i]->B[j]]}", true),
        ("{A[i]->A[j]:i+j=1}", true),
        ("{A[i]->A[j]:i!=j and 0<=i,j<=2}", true),
        ("{A[i]->A[i+1]; A[i]->A[i-1]}", true),
        ("{A[i,j]->A[k,l]:k+l<i+j}", false),
    ] {
        let graph: Relation = text.parse()?;
        assert_eq!(Closure::try_has_cycle(&graph, 128)?, Some(expected), "{text}");
    }
    Ok(())
}

#[test]
fn bounded_cycles_distinguish_a_witness_absence_unknown_and_errors() -> Result<()> {
    assert_eq!(Closure::try_has_cycle(&Relation::default(), 0)?, Some(false));
    let ring: Relation = "{A[i]->B[i]; B[i]->C[i]; C[i]->A[i]}".parse()?;
    let (budget, cyclic) = smallest(16, |budget| Closure::try_has_cycle(&ring, budget))?;
    assert!(cyclic);
    stops(0, || Closure::try_has_cycle(&ring, budget));
    // Every edge increases, so the search needs no fixed point.
    let growing: Relation = "{A[i]->A[2*i]:i>0}".parse()?;
    assert!(Closure::try_exact(&growing, 16)?.is_none());
    assert_eq!(Closure::try_has_cycle(&growing, 16)?, Some(false));
    let turning: Relation = "{A[i]->A[-2*i]:i!=0}".parse()?;
    assert_eq!(Closure::try_has_cycle(&turning, 16)?, None);
    let both = turning.union(&"{Z[]->Z[]}".parse()?);
    assert_eq!(Closure::try_has_cycle(&both, 16)?, Some(true));
    let delayed = turning.union(&"{Z[i]->Z[j]:i+j=1}".parse()?);
    assert!(Closure::try_exact(&delayed, 16)?.is_none());
    assert_eq!(Closure::try_has_cycle(&delayed, 16)?, Some(true));
    Ok(())
}

/// The paths of `graph` between the spaces named in `ends`.
fn between(graph: &str, ends: &[&str], budget: usize) -> Result<Relation> {
    let paths = Closure::try_between(&graph.parse()?, |space| named(space, ends), budget)?;
    Ok(paths.expect(graph))
}

#[test]
fn retained_spaces_end_paths_and_keep_direct_edges() -> Result<()> {
    let graph = "{ A[i]->X[i]; X[i]->B[i+1]; A[i]->B[i-1];
                   B[i]->B[i+1]; B[i]->Y[i]; Y[i]->C[i]; C[i]->A[i] }";
    let expected = "{ A[i]->B[i+1]; A[i]->B[i-1]; B[i]->B[i+1]; B[i]->C[i]; C[i]->A[i] }";
    same(&between(graph, &["A", "B", "C"], 32)?, expected)?;
    same(&between(graph, &["A", "B", "C", "X", "Y"], 7)?, graph)?;
    assert!(between(graph, &[], 7)?.is_empty()?);
    Ok(())
}

#[test]
fn eliminated_loops_repeat_zero_or_more_times_in_one_parameter_fiber() -> Result<()> {
    for moves in ["X[i]->X[i+1]:i<N", "X[i]->Y[i]:i<N; Y[i]->X[i+1]"] {
        let graph = format!(
            "[N,P]->{{ A[i]->X[i]:i>=0; {moves}; X[j]->A[j]:j<=N;
                       X[i]->B[i]:N<0 and i<=N }}"
        );
        let paths = between(&graph, &["A", "B"], 64)?;
        assert_eq!(paths.parameters(), ["N", "P"].map(Name::from));
        same(&paths, "[N,P]->{ A[i]->A[j]:0<=i<=j<=N }")?;
    }
    Ok(())
}

#[test]
fn between_selects_exact_tuple_keys_including_wrapping_and_arity() -> Result<()> {
    let graph: Relation = "{ [A[i]->B[j]]->T[i,j]; T[i,j]->T[i+j];
                             T[i]->[A[i]->C[i]]; [A[i]->C[j]]->T[j] }"
        .parse()?;
    let wrapped = Space::pair("", Space::tuple("A", 1)?, Space::tuple("B", 1)?)?;
    let t = Space::tuple("T", 1)?;
    let paths = Closure::try_between(&graph, |key| key == &wrapped || key == &t, 32)?.unwrap();
    same(&paths, "{ [A[i]->B[j]]->T[i+j]; T[i]->T[i] }")
}

#[test]
fn between_prunes_walks_that_cannot_connect_retained_spaces() -> Result<()> {
    // The budget covers the seven edges and no composition.
    let graph = "{ A[i]->B[i]; A[i]->X[i]; X[i]->Y[i]; Y[i]->X[2*i];
                   U[i]->V[i]; V[i]->U[2*i]; U[i]->B[i] }";
    same(&between(graph, &["A", "B"], 7)?, "{ A[i]->B[i] }")
}

#[test]
fn between_recounts_absorbed_guards_on_an_existing_edge() -> Result<()> {
    // The budget covers the six pieces and three compositions.
    let graph = "{ A[i]->X[i]; X[i]->Y[i]; A[i]->Y[i]:i<0;
                   A[i]->Y[i]:i>0; Y[i]->Z[i]; Z[i]->B[i] }";
    same(&between(graph, &["A", "B"], 9)?, "{ A[i]->B[i] }")
}

#[test]
fn between_shares_equal_compositions_and_budgets_the_named_results() -> Result<()> {
    let incoming: Relation = "[P]->{
        A[i]->X[i+1]:i<=P; A[i]->X[i+2]:i<=P;
        B[i]->X[i+1]:i<=P; B[i]->X[i+2]:i<=P
    }"
    .parse()?;
    let outgoing: Relation = "{
        X[j]->C[j+3]; X[j]->C[j+4];
        X[j]->[D[j+3]->E[]]; X[j]->[D[j+4]->E[]]
    }"
    .parse()?;
    let graph = incoming.union(&outgoing);
    let keep = |s: &Space| !named(s, &["X"]);
    let (budget, paths) = smallest(64, |budget| Closure::try_between(&graph, keep, budget))?;
    assert!(budget < 8 + 4 * 4, "equal sources and targets share their products");
    assert_eq!(paths.parameters(), ["P"].map(Name::from));
    assert_eq!(paths.basic_views().len(), 4);
    assert!(paths.is_equal(&incoming.then(&outgoing)?)?);
    Ok(())
}

#[test]
fn spare_search_coalesces_complete_path_unions_across_named_spaces() -> Result<()> {
    let graph = "[N,P]->{
        A[i]->X[i]; C[i]->X[i];
        X[i]->B[j]: j=i+1 and j<=N; X[i]->B[j]: j=i+2 and j<=N
    }";
    let expected = "[N,P]->{ A[i]->B[j]: j<=N and i<j<=i+2; C[i]->B[j]: j<=N and i<j<=i+2 }";
    // The two identical sources share the product. Both results remain
    // exact even if there is no budget to finish the coverage proof.
    for budget in [8, 9, 12, 128] {
        let paths = between(graph, &["A", "B", "C"], budget)?;
        assert_eq!(paths.parameters(), ["N", "P"].map(Name::from));
        same(&paths, expected)?;
        if budget == 128 {
            assert_eq!(paths.piece_count(), 2);
        }
    }
    Ok(())
}

#[test]
fn path_compaction_preserves_integer_holes_and_parameter_guards() -> Result<()> {
    for text in [
        "{ A[i]->B[i+1]; A[i]->B[i+3] }",
        "[N]->{ A[i]->B[i]: i<N; A[i]->B[i]: i>N }",
        // Bounding the shift and j-N alone would also admit i=N+1, j=N+2.
        "[N]->{ A[i]->B[i+1]: i<=N; A[i]->B[i+2]: i<=N }",
        "{ A[i]->B[j]: i%3=0 and j=1; A[i]->B[j]: i%3=2 and j=1 }",
        "{ A[i]->B[2i]; A[i]->B[2i+2] }",
    ] {
        same(&between(text, &["A", "B"], 1024)?, text)?;
    }
    Ok(())
}

#[test]
fn between_never_returns_a_partial_summary() -> Result<()> {
    let keep = |s: &Space| named(s, &["A"]);
    let graph: Relation = "{A[i]->X[i]; X[i]->A[i]; A[i]->Y[i]; Y[i]->A[i+1]}".parse()?;
    let (_, paths) = smallest(16, |budget| Closure::try_between(&graph, keep, budget))?;
    same(&paths, "{A[i]->A[i]; A[i]->A[i+1]}")?;
    let hard: Relation = "{A[i]->X[i]; X[i]->X[2*i]:i>0; X[i]->A[i]}".parse()?;
    assert!(Closure::try_between(&hard, keep, 16)?.is_none());
    stops(0, || Closure::try_between(&hard, keep, 16));
    Ok(())
}

#[test]
fn unknown_is_distinct_from_empty_and_solver_exhaustion() -> Result<()> {
    let edges: Relation = "{[i]->[2*i]:i>0}".parse()?;
    for budget in [0, 1, 16] {
        assert!(Closure::try_exact(&edges, budget)?.is_none());
    }
    assert!(Closure::try_exact(&Relation::default(), 0)?.unwrap().is_empty()?);
    stops(0, || Closure::try_exact(&edges, 64));
    Ok(())
}

#[test]
fn guarded_loops_match_enumeration_including_cycles_and_holes() -> Result<()> {
    // Alternate unit steps, skips and backwards branches with different
    // guards. Compute the oracle by eliminating one intermediate at a time.
    let branches = [(-1, 2, 1), (1, 3, 0), (2, 3, 1), (-2, 2, 0)];
    for mask in 1..16 {
        let selected: Vec<_> = branches
            .into_iter()
            .enumerate()
            .filter_map(|(i, b)| (mask & (1 << i) != 0).then_some(b))
            .collect();
        let parts = selected
            .iter()
            .map(|(d, m, r)| format!("A[i]->A[j]:-3<=i<=3 and -3<=j<=3 and j=i{d:+} and i%{m}={r}"))
            .collect::<Vec<_>>()
            .join(";");
        let graph: Relation = format!("{{{parts}}}").parse()?;
        let mut expected = BTreeSet::new();
        for x in -3_i64..=3 {
            for &(d, m, r) in &selected {
                if (-3..=3).contains(&(x + d)) && x.rem_euclid(m) == r {
                    expected.insert([x, x + d]);
                }
            }
        }
        for [mid, x, y] in grid([-3..=3, -3..=3, -3..=3], |_| true) {
            if expected.contains(&[x, mid]) && expected.contains(&[mid, y]) {
                expected.insert([x, y]);
            }
        }
        let paths = checked_closure(&graph, 4096, &expected)?.pairs(&Values::new(), 49)?;
        let index = |point: Point| i64::try_from(&point.coordinates[0]).unwrap();
        let observed: BTreeSet<_> = paths.into_iter().map(|(a, b)| [a, b].map(index)).collect();
        assert_eq!(observed, expected, "{parts}");
    }
    Ok(())
}

#[test]
fn unit_branches_fill_a_monotone_region() -> Result<()> {
    bounded(
        "[N]->{A[i,j,k]->A[i+1,j,k]: i-j<N; A[i,j,k]->A[i,j-1,k]: i-j<N}",
        "[N]->{A[i,j,k]->A[x,y,k]: x>=i and y<=j and i-j<x-y<=N}",
        64,
    )?;
    bounded(
        "[N]->{A[i,j,k]->A[i+1,j,k]:0<=i<N and 0<=j<=N and 0<=k<=N;
               A[i,j,k]->A[i,j+1,k]:0<=i<=N and 0<=j<N and 0<=k<=N;
               A[i,j,k]->A[i,j,k+1]:0<=i<=N and 0<=j<=N and 0<=k<N}",
        "[N]->{A[i,j,k]->A[x,y,z]:0<=i<=x<=N and 0<=j<=y<=N and 0<=k<=z<=N and i+j+k<x+y+z}",
        64,
    )
}

#[test]
fn different_or_nonmonotone_guards_do_not_authorize_crossings() -> Result<()> {
    for (input, absent) in [
        ("{A[i,j]->A[i+1,j]: i+j<5; A[i,j]->A[i,j+1]: i+j<4}", "{A[0,3]->A[0,5]}"),
        ("{A[i,j]->A[i+1,j]: j-i>=1; A[i,j]->A[i,j+1]: j-i>=0}", "{A[0,0]->A[1,0]}"),
        ("{A[i,j]->A[i+1,j]: i%2=0; A[i,j]->A[i,j+1]}", "{A[1,0]->A[2,0]}"),
    ] {
        if let Some(paths) = Closure::try_exact(&input.parse()?, 256)? {
            assert!(paths.intersection(&absent.parse()?)?.is_empty()?, "{input}");
        }
    }
    Ok(())
}
