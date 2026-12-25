use super::stops;
use icosa::runtime::with_budget;
use icosa::{
    Error, Expr, Point, Relation, Request, Result, Set, Space, Values,
    algebra::{Closure, set, tuple},
    optimization::{Optimum, Polyhedron, Rational},
    runtime::{Context, Limit, Work},
};
use std::cell::Cell;

fn scalars(n: usize) -> Result<Set> {
    let names = (0..n).map(|i| format!("A{i:03}[]")).collect::<Vec<_>>().join(";");
    format!("{{{names}}}").parse()
}

#[test]
fn enumeration_charges_holes_and_emits_overlapping_points_once() -> Result<()> {
    let set: Set = "{A[i]: -4<=i<=4 and i%2=0; A[i]: -2<=i<=3 and i!=1}".parse()?;
    let params = Values::new();
    let request = Request::default();
    let points = request.run(|| set.points(&params, 7))?;
    let expected = [-4, -2, -1, 0, 2, 3, 4].map(|i| Point::new("A", [i]));
    assert_eq!(points, expected);
    assert_eq!(request.count(Work::Scan), 9);
    assert_eq!(request.count(Work::Sample), 7);
    stops(request.total() - 1, || set.points(&params, 7));
    assert_eq!(set.points(&params, 6), Err(Error::Limit(Limit::Argument("points"))));
    Ok(())
}

#[test]
fn partial_blocks_carry_across_product_rows() -> Result<()> {
    let one = scalars(1)?;
    let short = scalars(31)?;
    let free = Request::new(Some(0), None);
    assert_eq!(free.run(|| short.product(&one))?.piece_count(), 31);
    assert_eq!(free.total(), 0);

    let two = scalars(2)?;
    let request = Request::new(Some(1), None);
    assert_eq!(request.run(|| short.product(&two))?.piece_count(), 62);
    assert_eq!(request.count(Work::Traversal), 1);
    Ok(())
}

#[test]
fn tuple_projection_counts_visits_across_spaces() -> Result<()> {
    let identity = scalars(32)?.identity()?;
    for project in [Relation::domain, Relation::range] {
        stops(0, || project(&identity));
        let exact = Request::new(Some(1), None);
        assert!(exact.run(|| project(&identity))?.is_equal(&scalars(32)?)?);
        assert_eq!(exact.count(Work::Traversal), 1);
    }
    Ok(())
}

#[test]
fn product_charges_full_blocks_across_outer_iterations() -> Result<()> {
    let spaces = scalars(128)?;
    let product = || spaces.product(&spaces);
    let units = 128 * 128 / 32;
    for limit in [0, units - 1] {
        let request = stops(limit, product);
        assert_eq!((request.total(), request.count(Work::Traversal)), (limit, limit));
    }
    let exact = Request::new(Some(units), None);
    assert_eq!(exact.run(product)?.piece_count(), 128 * 128);
    assert_eq!(exact.count(Work::Traversal), units);
    Ok(())
}

#[test]
fn sparse_range_product_only_visits_matching_output_ranges() -> Result<()> {
    let identity = scalars(128)?.identity()?;
    let request = Request::new(Some(8), None);
    let pairs = request.run(|| identity.range_product(&identity))?;
    assert_eq!(pairs.piece_count(), 128);
    assert_eq!(request.count(Work::Traversal), 8);
    assert!(pairs.domain()?.is_equal(&scalars(128)?)?);
    Ok(())
}

#[test]
fn subset_traversal_only_charges_the_inspected_prefix() -> Result<()> {
    let spaces = scalars(256)?;
    let complete = Request::default();
    assert!(complete.run(|| spaces.is_subset(&spaces))?);
    assert_eq!(complete.count(Work::Traversal), 8);
    let short = Request::default();
    assert!(!short.run(|| spaces.is_subset(&Set::default()))?);
    assert_eq!(short.count(Work::Traversal), 0);
    Ok(())
}

#[test]
fn integer_search_charges_the_same_work_for_any_number_of_workers() -> Result<()> {
    let weights = [
        32, 58, 36, 23, 36, 93, 34, 55, 60, 70, 94, 78, 48, 23, 85, 30, 65, 87, 37, 44, 51, 94, 49,
        93, 23, 70,
    ];
    let names: Vec<_> = (0..weights.len()).map(|i| format!("x{i}")).collect();
    let bounds: Vec<_> = names.iter().map(|x| format!("0<={x}<=1")).collect();
    let sum: Vec<_> = weights.iter().zip(&names).map(|(w, x)| format!("{w}*{x}")).collect();
    let subset: Set =
        format!("{{[{}]:{} and {}=734}}", names.join(","), bounds.join(" and "), sum.join("+"))
            .parse()?;
    let charge = |workers| -> Result<usize> {
        let request = Request::default();
        assert!(!Context::new(workers)?.run(|| request.run(|| subset.is_empty()))?);
        Ok(request.total())
    };
    let serial = charge(1)?;
    for _ in 0..4 {
        assert_eq!(charge(if cfg!(feature = "parallel") { 4 } else { 1 })?, serial);
    }
    Ok(())
}

#[test]
fn a_repeated_condition_is_kept_once() -> Result<()> {
    let i = Expr::var("i");
    let guards = || (0..20_000).map(|_| i.ge(0));
    let request = Request::default();
    let listed = request.run(|| set([tuple("A", [&i])], guards()))?;
    assert_eq!(request.count(Work::Expansion), 0);
    let joined = guards().reduce(|a, b| a & b).expect("a guard");
    let request = Request::default();
    assert_eq!(request.run(|| set([tuple("A", [&i])], [joined]))?, listed);
    assert_eq!(request.count(Work::Expansion), 0);
    assert_eq!(listed, "{ A[i] : i >= 0 }".parse::<Set>()?);
    Ok(())
}

#[test]
fn a_closure_beyond_a_solver_cap_is_a_cover() -> Result<()> {
    // The composition through B has more products than the solver expands.
    let pieces: Vec<_> = (0..300).map(|k| format!("A[{k}] -> B[j]; B[{k}] -> C[j]")).collect();
    let edges: Relation = format!("{{ {} }}", pieces.join("; ")).parse()?;
    let budget = 1_000_000;
    let exact = Closure::try_exact(&edges, budget);
    assert!(matches!(exact, Err(Error::Limit(Limit::Cap(_)))), "{exact:?}");
    let cover = Closure::compute(&edges, budget)?;
    assert!(!cover.is_exact());
    assert!("{ A[0] -> C[5] }".parse::<Relation>()?.is_subset(cover.relation())?);
    let powers = edges.powers(budget)?;
    assert!(!powers.is_exact());
    assert!("{ [2] -> [A[0] -> C[5]] }".parse::<Relation>()?.is_subset(powers.relation())?);
    Ok(())
}

#[test]
fn a_missing_tuple_at_a_block_boundary_spends_exactly_two_units() -> Result<()> {
    let spaces = scalars(256)?;
    // The first missing tuple finishes one traversal block and needs one sample.
    let prefix = scalars(31)?;
    let pool = Context::new(if cfg!(feature = "parallel") { 2 } else { 1 })?;
    let check = || pool.run(|| spaces.is_subset(&prefix));
    assert!(!check()?);
    assert_eq!(stops(1, check).total(), 1);
    let exact = Request::new(Some(2), None);
    assert!(!exact.run(check)?);
    assert_eq!(exact.count(Work::Traversal), 1);
    assert_eq!(exact.count(Work::Sample), 1);
    Ok(())
}

#[test]
fn lex_min_reports_the_first_tuple_error_across_batch_sizes() -> Result<()> {
    let failures: Set = "[N] -> { Z[i]; B[N] }".parse()?;
    let pool = Context::new(if cfg!(feature = "parallel") { 2 } else { 1 })?;
    for n in [127, 128, 129] {
        let set = scalars(n - 2)?.union(&failures);
        let query = |params| pool.run(|| set.lex_min(&params));
        assert_eq!(query(Values::new()), Err(Error::Missing("N".into())));
        assert_eq!(query(Values::from([("N".into(), 0.into())])), Err(Error::Unbounded));
    }
    Ok(())
}

#[test]
fn empty_space_updates_do_not_escape_after_exhaustion() -> Result<()> {
    let names = (0..64).map(|i| format!("A{i}[]:false")).collect::<Vec<_>>().join(";");
    let incoming: Set = format!("[P]->{{{names}}}").parse()?;
    assert_eq!(incoming.spaces().len(), 64);
    stops(0, || incoming.is_empty());
    let values = Values::from([("P".into(), 1.into())]);
    stops(0, || incoming.bind(&values));
    let mut known: Set = "{ B[] }".parse()?;
    let before = known.to_string();
    stops(0, || known.try_extend(&incoming, 256));
    assert_eq!(known.to_string(), before);
    Ok(())
}

#[test]
fn graph_work_is_independent_of_search_exhaustion() -> Result<()> {
    let edges = (0..128).map(|i| format!("A{i}[i]->A{i}[i+1]")).collect::<Vec<_>>().join(";");
    let graph: Relation = format!("{{{edges}}}").parse()?;
    assert!(Closure::try_between(&graph, |_| true, 127)?.is_none());
    stops(0, || Closure::try_exact(&graph, 128));
    stops(0, || Closure::try_has_cycle(&graph, 128));
    let query = || Closure::try_between(&graph, |_| true, 128);
    let full = Request::default();
    assert!(full.run(query)?.unwrap().is_equal(&graph)?);
    assert!(full.count(Work::Traversal) > 128 / 32);
    stops(full.total() - 1, query);
    let exact = Request::new(Some(full.total()), None);
    assert!(exact.run(query)?.unwrap().is_equal(&graph)?);
    Ok(())
}

#[test]
fn cancelling_in_a_selector_stops_the_remaining_callbacks() -> Result<()> {
    let graph = scalars(128)?.identity()?;
    let request = Request::default();
    let calls = Cell::new(0);
    let keep = |_: &Space| {
        calls.set(calls.get() + 1);
        request.cancel();
        true
    };
    let result = request.run(|| Closure::try_between(&graph, keep, 128));
    assert_eq!(result.unwrap_err(), Error::Cancelled);
    assert_eq!(calls.get(), 1);
    Ok(())
}

#[test]
fn optional_proofs_spend_only_their_local_allowance() -> Result<()> {
    let set: Set = "[N] -> { A[i] : -N<=i<N and 1<=N<=20 }".parse()?;
    let range = || set.axis_range(0);
    let measured = Request::default();
    let answer = measured.run(range)?;
    assert_eq!(answer, Some((Some((-20).into()), Some(19.into()))));
    let work = measured.total();
    assert!(work > 0);
    assert_eq!(with_budget(work - 1, range)?, None);
    assert_eq!(with_budget(work, range)?, Some(answer.clone()));

    let outer = Request::new(Some(work * 2 - 1), None);
    let result = outer.run(|| {
        assert_eq!(with_budget(work - 1, range)?, None);
        assert_eq!(outer.total(), work - 1);
        range()
    })?;
    assert_eq!(result, answer);
    assert_eq!(outer.total(), work * 2 - 1);

    stops(work - 1, || with_budget(work - 1, range));
    Ok(())
}

#[test]
fn a_request_follows_library_workers_but_no_thread_the_caller_starts() -> Result<()> {
    let set: Set = "[N] -> { A[i] : -N<=i<N and 1<=N<=20 }".parse()?;
    let range = || set.axis_range(0);
    let answer = range()?;
    let pool = Context::new(1)?;
    stops(0, || pool.run(range));
    assert_eq!(with_budget(0, || pool.run(range))?, None);

    let spawned = || std::thread::scope(|scope| scope.spawn(range).join().unwrap());
    let detached = Request::new(Some(0), None);
    assert_eq!(detached.run(spawned)?, answer);
    assert_eq!(detached.total(), 0);
    assert_eq!(with_budget(0, spawned)?, Some(answer));
    Ok(())
}

#[test]
fn the_workspace_limit_does_not_count_algebra_or_plain_simplex_tables() -> Result<()> {
    let floors: Set = "{ A[i,j] : 0<=i<=40 and 3*floor(i/3)<=j<=i }".parse()?;
    let band: Set = "{ A[i,j] : 0<=i<=40 and i-2<=j<=i }".parse()?;
    let halves: Relation = "{ [i] -> [floor(i/2)] : i >= 0 }".parse()?;
    let request = Request::default().with_workspace_limit(0);
    request.run(|| {
        assert!(floors.is_subset(&band)?);
        let (_, pieces) = halves.explicit_pieces()?.remove(0);
        assert_eq!(pieces[0].evaluate(&[7.into()], &Values::new())?, Some(vec![3.into()]));
        let mut lp = Polyhedron::new(1, vec![vec![(-1).into(), 5.into()]])?.simplex();
        let Optimum::Finite { value, .. } = lp.maximize(&[1.into()])? else {
            panic!("a bounded interval has a maximum");
        };
        assert_eq!(value, Rational::from_integer(5.into()));
        Ok(())
    })?;
    assert!(request.count(Work::Pivot) > 0);
    assert_eq!(request.peak_workspace_bytes(), 0);
    Ok(())
}

#[test]
fn clones_of_a_request_share_its_workspace_limit() {
    let handle = Request::default();
    let request = handle.clone().with_workspace_limit(1 << 20);
    assert_eq!(handle.workspace_limit(), Some(1 << 20));
    let reset = request.with_workspace_limit(None);
    assert_eq!((reset.workspace_limit(), handle.workspace_limit()), (None, None));
}

#[test]
fn nested_allowances_distinguish_unknown_empty_and_errors() -> Result<()> {
    let empty: Set = "{A[i]:false}".parse()?;
    assert_eq!(with_budget(100, || empty.axis_range(0))?, Some(None));
    let set: Set = "{A[i]:i>=1}".parse()?;
    let range = || set.axis_range(0);
    assert_eq!(with_budget(0, || with_budget(100, range))?, None);
    assert_eq!(with_budget(100, || with_budget(0, range))?, Some(None));

    let invalid = || {
        let _ = range();
        set.axis_range(1)
    };
    assert!(matches!(with_budget(0, invalid), Err(Error::Invalid(_))));
    assert!(matches!(with_budget(0, || with_budget(100, invalid)), Err(Error::Invalid(_))));
    let request = Request::default();
    let cancelled = request.run(|| {
        with_budget(0, || {
            request.cancel();
            range()
        })
    });
    assert_eq!(cancelled, Err(Error::Cancelled));
    Ok(())
}

#[test]
fn budget_covers_wide_unions_even_for_difference_constraints() -> Result<()> {
    let parts =
        (0..80).map(|i| format!("{{A[{}]}}", i * 2).parse::<Set>()).collect::<Result<Vec<_>>>()?;
    let union = Set::union_all(&parts);
    let range = || union.axis_range(0);
    assert_eq!(with_budget(1, range)?, None);
    assert_eq!(range()?, Some((Some(0.into()), Some(158.into()))));
    Ok(())
}

#[test]
fn optional_bounds_search_disequalities_without_expanding_them() -> Result<()> {
    let set: Set = "{ A[t,a,b,c,d,e,f] : 0<=t<40*floor(t/40)+39 and
        a!=0 and b!=0 and c!=0 and d!=0 and e!=0 and f!=0 }"
        .parse()?;
    let request = Request::default();
    let prepared = request.run(|| set.clone().prepare_comparison(2))?;
    assert_eq!(request.count(Work::Expansion), 0);
    assert_eq!(prepared.as_ref(), &set);
    Ok(())
}
