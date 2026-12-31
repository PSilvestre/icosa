#[path = "support/compile.rs"]
mod compile;
use compile::{compile, run};
use icosa::schedule::{Anchor, Band, Clock, Entry, Mark, Step};
use icosa::{
    Accesses, Affine, Edit, Error, Name, Problem, Relation, Request, Schedule, Set, Solver, Space,
    Values,
    runtime::{Limit, Work},
    schedule::{Bound, Level, LoopIndex, Notes, Times},
};
use std::ops::Range;

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

fn nm(name: &str) -> Name {
    Name::from(name)
}

/// Run every statement at tick i. Statement order and coordinates break the ties.
fn clock(p: &Problem, names: &[&str]) -> icosa::Result<Schedule> {
    let order = names.iter().map(|&name| (name.into(), 0)).collect();
    p.check_clock(Clock { order, coefficients: vec![1] })
}

/// The levels of `map` without tie-breaks. Instances with equal times are unordered.
fn banded(p: &Problem, map: &str, bands: Vec<Band>) -> icosa::Result<Schedule> {
    let map = map.parse::<Relation>()?.restrict_domain(p.domain())?;
    Schedule::new(p.clone(), Times::from_maps([&map])?, Notes { bands, ..Notes::default() })
}

/// A band on a schedule without branches.
fn band(levels: Range<usize>, permutable: bool, coincident: &[bool]) -> Band {
    Band { path: vec![], levels, permutable, coincident: coincident.to_vec() }
}

/// The path, first level and end of each noted band, in path order.
fn placed(schedule: &Schedule) -> Vec<(Vec<usize>, usize, usize)> {
    let place = |band: &Band| (band.path.clone(), band.levels.start, band.levels.end);
    let mut bands: Vec<_> = schedule.notes().bands.iter().map(place).collect();
    bands.sort();
    bands
}

/// Split a schedule without branches.
fn split(depth: usize, filters: Vec<Set>, unordered: bool) -> Edit {
    Edit::Split { path: vec![], depth, filters, unordered }
}

fn tile(path: &[usize], sizes: &[u32]) -> Edit {
    Edit::Tile { path: path.to_vec(), sizes: sizes.to_vec() }
}

fn level(value: impl Into<icosa::Int>) -> Level {
    Level { value: Affine::constant(value), divisor: 1.into(), unordered: false }
}

/// Coordinate `axis` as a level.
fn axis(axis: u16) -> Level {
    Level { value: LoopIndex::Coordinate(axis).affine(), ..level(0) }
}

fn entry(name: &str, active: &str, levels: Vec<Level>, tail: usize) -> icosa::Result<Entry> {
    Entry::new(Space::tuple(name, 1)?, &active.parse()?, levels, vec![], tail)
}

/// The schedule read from its own file. It keeps the rules, the order, the bands and the anchors.
fn reload(schedule: &Schedule) -> Result<Schedule> {
    let saved = Schedule::from_json(&schedule.to_json()?)?;
    assert!(saved.order(None)?.is_equal(&schedule.order(None)?)?);
    assert_eq!(placed(&saved), placed(schedule));
    let (rules, expected) = (saved.problem().rules(), schedule.problem().rules());
    assert_eq!(rules.len(), expected.len());
    for (rule, expected) in rules.iter().zip(expected) {
        assert_eq!((rule.name(), rule.kind()), (expected.name(), expected.kind()));
        assert!(rule.pairs().is_equal(expected.pairs())?);
    }
    assert_same_anchors(&saved.notes().anchors, &schedule.notes().anchors)?;
    Ok(saved)
}

fn assert_same_anchors(anchors: &[Anchor], expected: &[Anchor]) -> Result<()> {
    assert_eq!(anchors.len(), expected.len());
    for (anchor, expected) in anchors.iter().zip(expected) {
        assert_eq!((&anchor.path, anchor.depth), (&expected.path, expected.depth));
        assert!(anchor.prefix.is_equal(&expected.prefix)?);
    }
    Ok(())
}

fn check_order_budget(
    query: impl Fn() -> icosa::Result<Relation>,
    expected: &Relation,
) -> Result<()> {
    let request = Request::default();
    let order = request.run(&query)?;
    assert!(order.is_equal(expected)?);
    assert_eq!(order.parameters(), expected.parameters());
    assert!(request.count(Work::Traversal) > 0);
    let exact = Request::new(Some(request.total()), None);
    assert_eq!(exact.run(&query)?, order);
    for limit in [0, request.total() - 1] {
        let short = Request::new(Some(limit), None);
        assert_eq!(short.run(&query), Err(Error::Limit(Limit::Work)));
    }
    Ok(())
}

#[test]
fn complete_orders_preserve_domain_guards_and_schedule_parameters() -> Result<()> {
    let domain = "[N] -> { A[] : N>0; B[]; C[]; D[]; E[]; F[]; G[]; H[] : false }".parse()?;
    let p = Problem::new(domain, [])?;
    let map = "[K,L] -> { A[]->[K]; B[]->[0]; C[]->[0]; D[]->[0];
                          E[]->[0]; F[]->[0]; G[]->[0]; H[]->[L] }";
    let active = map.parse::<Relation>()?.restrict_domain(p.domain())?;
    let expected = active.lex_less_than(&active)?;
    let schedule = banded(&p, map, vec![band(0..1, true, &[true])])?;
    let serial = schedule.serial();
    check_order_budget(|| schedule.order(None), &expected)?;
    check_order_budget(|| serial.order(Some(1)), &expected)?;
    let map = schedule.map()?;
    let total = map.lex_less_than(&map)?.align_params(expected.parameters())?;
    check_order_budget(|| serial.order(None), &total)
}

#[test]
fn split_comparisons_accumulate_across_space_pairs() -> Result<()> {
    let p: Problem = "domain={A[i]:0<=i<4; B[i]:0<=i<4}".parse()?;
    let filters =
        (0..4).map(|i| format!("{{A[{i}]; B[{i}]}}").parse()).collect::<icosa::Result<Vec<_>>>()?;
    let schedule = clock(&p, &["A", "B"])?.edit(&[split(0, filters, true)])?;
    let expected = "{A[i]->B[i]:0<=i<4}".parse()?;
    let pairs = p.domain().product(p.domain())?;
    check_order_budget(|| schedule.order(None), &expected)?;
    check_order_budget(|| schedule.times().ordered(&pairs, None), &expected)
}

#[test]
fn split_occurrences_charge_comparisons_within_a_single_space() -> Result<()> {
    let p: Problem = "domain={A[i]:0<=i<8}".parse()?;
    let filters =
        (0..8).map(|i| format!("{{A[{i}]}}").parse()).collect::<icosa::Result<Vec<_>>>()?;
    let schedule = clock(&p, &["A"])?.edit(&[split(0, filters, true)])?;
    let empty = Relation::default();
    let pairs = p.domain().product(p.domain())?;
    check_order_budget(|| schedule.order(None), &empty)?;
    check_order_budget(|| schedule.times().ordered(&pairs, None), &empty)?;
    check_order_budget(|| schedule.times().ordered(&pairs, Some(1)), &empty)?;
    let serial = schedule.serial();
    let expected = "{A[i]->A[j]:0<=i<j<8}".parse()?;
    check_order_budget(|| serial.order(Some(1)), &expected)?;
    check_order_budget(|| serial.order(None), &expected)
}

/// The instances in execution order at `N = n`.
fn trace(schedule: &Schedule, n: i32) -> Result<Vec<String>> {
    let params = Values::from([("N".into(), n.into())]);
    let checked = schedule.instantiate(&params, 8)?;
    Ok(checked.plan().0.iter().flat_map(Step::points).map(ToString::to_string).collect())
}

/// The even instances in tiles of 3 next to the odd ones, without an order between them.
fn halves() -> Result<Schedule> {
    let p: Problem = "domain=[N]->{A[i]:-3<=i<N}".parse()?;
    let halves =
        vec!["[N]->{A[i]:-3<=i<N and i%2=0}".parse()?, "[N]->{A[i]:-3<=i<N and i%2=1}".parse()?];
    Ok(clock(&p, &["A"])?.edit(&[
        split(0, halves, true),
        Edit::Mark { path: vec![0], level: None, name: "even".into() },
        tile(&[0], &[3]),
    ])?)
}

#[test]
fn unordered_children_leave_their_instances_incomparable() -> Result<()> {
    let schedule = halves()?;
    assert!(schedule.clock().is_none());
    let sample = "[N]->{A[0]->A[1]:N>3; A[1]->A[3]:N>3; A[2]->A[0]:N>3}".parse()?;
    let times = schedule.times();
    assert!(times.ordered(&sample, None)?.is_equal(&"[N]->{A[1]->A[3]:N>3}".parse()?)?);
    assert!(times.ordered(&sample, Some(1))?.is_empty()?);
    assert!(!schedule.guarantees(&"[N]->{A[1]->A[0]:N>3}".parse()?)?);
    Ok(())
}

#[test]
fn filtered_paths_match_the_compiled_serial_trace() -> Result<()> {
    let schedule = halves()?;
    let (p, times) = (schedule.problem(), schedule.times());
    // The branch, the tiled tick and the tie-breaks rank and i. Only the even child is tiled.
    let shape = |entry: &Entry| (entry.path(), entry.levels().len(), entry.tail());
    assert_eq!(times.entries().map(shape).collect::<Vec<_>>(), [(vec![0], 5, 3), (vec![1], 4, 2)]);
    assert_eq!(placed(&schedule), [(vec![0], 1, 3), (vec![1], 1, 2)]);
    assert_eq!(
        schedule.notes().marks,
        [Mark { path: vec![0], depth: 1, name: "even".into(), moves: false }]
    );
    let notes = Notes { bands: schedule.bands()?, ..schedule.notes().clone() };
    let rebuilt = Schedule::new(p.clone(), times.clone(), notes)?;
    assert!(schedule.order(None)?.is_equal(&rebuilt.order(None)?)?);

    assert!(schedule.map()?.domain()?.is_equal(p.domain())?);
    check_emitted(schedule.rust()?)?;
    assert_eq!(
        trace(&schedule, 5)?,
        ["A[-2]", "A[0]", "A[2]", "A[4]", "A[-3]", "A[-1]", "A[1]", "A[3]"]
    );
    Ok(())
}

#[test]
fn filters_need_exact_coverage_and_disjointness() -> Result<()> {
    let p: Problem = "domain={A[i]:0<=i<4}".parse()?;
    let schedule = clock(&p, &["A"])?;
    for invalid in ["{A[1];A[3]}", "{A[2]}", "{A[2];A[4]}"] {
        let filters = vec!["{A[0];A[1]}".parse()?, invalid.parse()?];
        assert!(schedule.edit(&[split(0, filters, false)]).is_err());
    }
    assert!(schedule.guarantees(&"{A[0]->A[1]}".parse()?)?);
    Ok(())
}

#[test]
fn a_child_without_instances_has_no_band() -> Result<()> {
    let p: Problem = "domain={A[i]:0<=i<4; B[]:false}".parse()?;
    let mapped = Schedule::from_map(p.clone(), &"{A[i]->[i]:0<=i<4}".parse()?)?;
    for schedule in [clock(&p, &["A", "B"])?, mapped] {
        let edit = schedule.split(0, &[&[nm("A")], &[nm("B")]], false)?;
        let divided = schedule.edit(&[edit])?;
        assert_eq!(placed(&divided), [(vec![0], 1, 2)]);
        assert_eq!(divided.path(nm("B"))?, [1]);
        reload(&divided)?;
    }
    let empty = clock(&"domain={B[]:false}".parse()?, &["B"])?;
    assert_eq!(placed(&empty), []);
    reload(&empty)?;
    Ok(())
}

#[test]
fn a_schedule_of_analyzed_accesses_reloads() -> Result<()> {
    let p: Problem = "domain={A[i]:0<=i<8}".parse()?;
    let writes = "{A[i]->M[i%3]:0<=i<8}".parse()?;
    let accesses = Accesses { must_writes: writes, ..Accesses::default() };
    let dependences = accesses.analyze(p.domain(), clock(&p, &["A"])?.times())?;
    let schedule = dependences.problem()?.solve(&Solver::default())?;
    dependences.check(&reload(&schedule)?)?;
    Ok(())
}

#[test]
fn false_band_claims_are_invalid_and_a_batch_of_edits_is_checked_once() -> Result<()> {
    let p: Problem = "domain={A[i,j]:0<=i<3 and 0<=j<3}
        carry={A[i,j]->A[i+1,j-1]}"
        .parse()?;
    let claim = |permutable, coincident: &[bool]| {
        banded(&p, "{A[i,j]->[i,j]}", vec![band(0..2, permutable, coincident)])
    };
    assert!(matches!(claim(true, &[false, true]), Err(Error::Invalid(_))));
    assert!(matches!(claim(false, &[true, true]), Err(Error::Invalid(_))));
    let schedule = claim(false, &[false, true])?;
    assert_eq!(schedule.bands()?, [band(0..2, false, &[false, true])]);
    let swap = Edit::Interchange { path: vec![], a: 0, b: 1 };
    assert!(matches!(
        schedule.edit(std::slice::from_ref(&swap)),
        Err(Error::Violation(w)) if w.rule == Some(nm("carry"))
    ));
    let twice = schedule.edit(&[swap.clone(), swap])?;
    assert!(twice.order(None)?.is_equal(&schedule.order(None)?)?);
    Ok(())
}

#[test]
fn a_serial_schedule_orders_instances_without_levels() -> Result<()> {
    let tied: Problem = "domain={U[];V[]}".parse()?;
    let untimed = tied
        .domain()
        .spaces()
        .map(|space| Entry::new(space.clone(), tied.domain(), vec![], vec![], 0));
    let times = Times::new(untimed.collect::<icosa::Result<Vec<_>>>()?)?;
    let schedule = Schedule::new(tied, times, Notes::default())?;
    assert!(schedule.order(None)?.is_empty()?);
    assert!(schedule.serial().guarantees(&"{U[]->V[]}".parse()?)?);
    Ok(())
}

#[test]
fn an_instance_required_before_itself_is_a_violation_and_not_a_missing_order() -> Result<()> {
    let p: Problem = "domain={A[i]:0<=i<3}\nself={A[i]->A[i]}".parse()?;
    let rejected = banded(&p, "{A[i]->[i]}", vec![]);
    assert!(matches!(
        rejected,
        Err(Error::Violation(w)) if w.reason == icosa::schedule::OrderFailure::Reversed
    ));
    Ok(())
}

#[test]
fn an_anchor_includes_the_branch_rank_and_only_its_active_filter() -> Result<()> {
    let p: Problem = "domain={A[i]:0<=i<4; B[i]:0<=i<4}".parse()?;
    let child = |name: &str, index: usize| {
        let levels = vec![level(index), axis(0)];
        Entry::new(Space::tuple(name, 1)?, p.domain(), levels, vec![0], 2)
    };
    let times = Times::new([child("A", 0)?, child("B", 1)?])?;
    let anchor = |prefix: &str| -> icosa::Result<Anchor> {
        let options = vec!["unroll".into()];
        Ok(Anchor { path: vec![0], depth: 2, options, prefix: prefix.parse()? })
    };
    let noted = |anchor| {
        let claim = |child: usize| Band { path: vec![child], ..band(1..2, true, &[true]) };
        let notes = Notes {
            bands: vec![claim(0), claim(1)],
            marks: vec![Mark { path: vec![0], depth: 1, name: "fixed".into(), moves: false }],
            anchors: vec![anchor],
            ..Notes::default()
        };
        Schedule::new(p.clone(), times.clone(), notes)
    };
    let wrong = noted(anchor("{A[i]->[1,i]:0<=i<4}")?);
    assert!(matches!(wrong, Err(Error::Invalid(_))));
    let schedule = noted(anchor("{A[i]->[0,i]:0<=i<4}")?)?;
    let fixed = tile(&schedule.path(nm("A"))?, &[2]);
    assert!(matches!(schedule.edit(&[fixed]), Err(Error::Unsupported(_))));
    let edited = schedule.edit(&[tile(&schedule.path(nm("B"))?, &[2])])?;
    let strip = Edit::Strip { statements: vec![nm("A")], level: 1, size: 2 };
    assert!(matches!(edited.serial().edit(&[strip]), Err(Error::Unsupported(_))));
    Ok(())
}

#[test]
fn a_band_only_sees_edges_tied_at_tile_entry() -> Result<()> {
    let tiled = |problem: &Problem, permutable| {
        let bands = vec![band(0..1, true, &[false]), band(1..3, permutable, &[false, true])];
        banded(problem, "{A[i,j]->[floor(i/2),i,j]}", bands)
    };
    for (i, crosses_tile) in [(-2, false), (-1, true)] {
        let problem: Problem =
            format!("domain={{A[i,j]:-2<=i<=0 and 0<=j<=1}}\ncarry={{A[i,1]->A[i+1,0]:i={i}}}")
                .parse()?;
        let schedule = tiled(&problem, crosses_tile)?;
        let pairs = problem.rules()[0].pairs();
        assert_eq!(schedule.times().ordered(pairs, Some(1))?.is_equal(pairs)?, crosses_tile);
        assert!(schedule.guarantees(pairs)?);
        if !crosses_tile {
            assert!(matches!(tiled(&problem, true), Err(Error::Invalid(_))));
        }
    }
    Ok(())
}

#[test]
fn expansion_allows_repeated_reads_and_rejects_repeated_mutations() -> Result<()> {
    let p: Problem = "domain={R[]}".parse()?;
    let q: Problem = "domain={E[i]:0<=i<2}".parse()?;
    let old = clock(&p, &["R"])?;
    let new = clock(&q, &["E"])?;
    let contraction: Relation = "{E[i]->R[]:0<=i<2}".parse()?;
    let reads =
        Accesses { reads: "{R[]->M[]}".parse()?, entry: "{M[]}".parse()?, ..Accesses::default() };
    let expanded = Accesses { reads: contraction.then(&reads.reads)?, ..reads.clone() };
    let before = Bound::new(old.clone(), reads.analyze(p.domain(), old.times())?)?;
    let after = expanded.analyze(q.domain(), new.times())?;
    let result = before.expand(new.clone(), &contraction, &after)?;
    let result = result.schedule();
    assert!(result.problem().domain().is_equal(q.domain())?);
    reload(result)?;
    assert!(before.expand(new.clone(), &"{E[0]->R[]}".parse()?, &after).is_err());
    let writes = Accesses { must_writes: reads.reads, ..Accesses::default() };
    let expanded = Accesses { must_writes: expanded.reads, ..Accesses::default() };
    let before = Bound::new(old.clone(), writes.analyze(p.domain(), old.times())?)?;
    let after = expanded.analyze(q.domain(), new.times())?;
    assert!(before.expand(new, &contraction, &after).is_err());
    Ok(())
}

#[test]
fn copy_extension_is_bound_to_the_active_prefix_and_producer() -> Result<()> {
    let p: Problem = "domain={W[i]:0<=i<4}".parse()?;
    let q: Problem = "domain={W[i]:0<=i<4;Copy[i]:0<=i<4}".parse()?;
    let old = clock(&p, &["W"])?;
    let new = clock(&q, &["W", "Copy"])?;
    let new = new.edit(&[new.split(1, &[&[nm("W")], &[nm("Copy")]], false)?])?;
    let original = Accesses { must_writes: "{W[i]->M[i]:0<=i<4}".parse()?, ..Accesses::default() };
    let extended = Accesses {
        must_writes: "{W[i]->M[i]:0<=i<4;Copy[i]->T[i]:0<=i<4}".parse()?,
        reads: "{Copy[i]->M[i]:0<=i<4}".parse()?,
        ..Accesses::default()
    };
    let before = Bound::new(old.clone(), original.analyze(p.domain(), old.times())?)?;
    let after = extended.analyze(q.domain(), new.times())?;
    let placement = "{[i]->Copy[i]:0<=i<4}".parse()?;
    let inserted = before.extend(new.clone(), &placement, 1, &after)?;
    let inserted = inserted.schedule();
    assert!(inserted.guarantees(&"{W[1]->Copy[1]}".parse()?)?);
    for schedule in [inserted, &reload(inserted)?] {
        assert!(matches!(schedule.edit(&[tile(&[], &[2])]), Err(Error::Invalid(_))));
    }
    let wrong = "{[i+1]->Copy[i]:0<=i<4}".parse()?;
    assert!(before.extend(new, &wrong, 1, &after).is_err());
    Ok(())
}

#[test]
fn an_outer_tile_moves_the_notes_below_it() -> Result<()> {
    let p: Problem = "domain={A[i,j]:0<=i<4 and 0<=j<4}".parse()?;
    let halves = vec![
        "{A[i,j]:0<=i<4 and 0<=j<4 and j%2=0}".parse()?,
        "{A[i,j]:0<=i<4 and 0<=j<4 and j%2=1}".parse()?,
    ];
    let schedule = banded(&p, "{A[i,j]->[i,j]}", vec![band(0..2, false, &[])])?.edit(&[
        split(1, halves, false),
        Edit::Mark { path: vec![1], level: None, name: "odd".into() },
    ])?;
    assert_eq!(placed(&schedule), [(vec![], 0, 1), (vec![0], 2, 3), (vec![1], 2, 3)]);
    let tiled = schedule.edit(&[tile(&[], &[2])])?;
    assert_eq!(placed(&tiled), [(vec![], 0, 2), (vec![0], 3, 4), (vec![1], 3, 4)]);
    assert_eq!(
        tiled.notes().marks,
        [Mark { path: vec![1], depth: 3, name: "odd".into(), moves: false }]
    );
    assert!(tiled.order(None)?.is_equal(&schedule.order(None)?)?);
    Ok(())
}

#[test]
fn edits_keep_the_tie_breaks_and_never_move_them() -> Result<()> {
    let p: Problem = "domain={A[i]:0<=i<4; B[i]:0<=i<4}\nfirst={B[i]->A[i]}".parse()?;
    let schedule = clock(&p, &["B", "A"])?;
    let halves =
        || -> icosa::Result<_> { Ok(vec!["{A[i]:0<=i<4}".parse()?, "{B[i]:0<=i<4}".parse()?]) };
    for edit in [
        Edit::Interchange { path: vec![], a: 0, b: 1 },
        tile(&[], &[2, 2]),
        tile(&[], &[0]),
        tile(&[0], &[2]),
        split(2, halves()?, false),
    ] {
        assert!(matches!(schedule.edit(&[edit]), Err(Error::Invalid(_))));
    }
    // Only the tail runs B before A.
    let tiled = schedule.edit(&[tile(&[], &[2])])?;
    assert!(tiled.times().entries().all(|entry| (entry.levels().len(), entry.tail()) == (4, 2)));
    assert!(tiled.order(None)?.is_equal(&schedule.order(None)?)?);
    let separated = schedule.edit(&[split(1, halves()?, false)]);
    assert!(matches!(
        separated,
        Err(Error::Violation(w)) if w.reason == icosa::schedule::OrderFailure::Reversed
    ));
    Ok(())
}

#[test]
fn an_explicit_entry_stays_whole_on_a_union_domain() -> Result<()> {
    let p: Problem = "domain={A[i]:0<=i<4; A[i]:6<=i<9}\nnext={A[i]->A[i+1]}".parse()?;
    let schedule = p.solve(&Solver::default())?;
    let marked = schedule.edit(&[Edit::Mark { path: vec![], level: None, name: "all".into() }])?;
    for schedule in [&schedule, &marked] {
        assert_eq!(schedule.times().entries().count(), 1);
        let rows = schedule.rows().expect("affine rows");
        assert_eq!(rows[0][&nm("A")].coefficients, [1]);
    }
    let tiled = schedule.edit(&[tile(&[], &[2])])?;
    assert_eq!(tiled.times().entries().count(), 1);
    assert!(tiled.rows().is_none());
    Ok(())
}

#[test]
fn every_instance_has_one_list_of_levels() -> Result<()> {
    // Two times for A[0] would put it both before and after B[0].
    for second in [2, 0] {
        let times = Times::new([
            entry("A", "{A[0]}", vec![level(0)], 1)?,
            entry("A", "{A[0]}", vec![level(second)], 1)?,
            entry("B", "{B[0]}", vec![level(1)], 1)?,
        ]);
        assert!(matches!(times, Err(Error::Invalid(_))));
    }
    // Entries that can tie agree on the role of the next level.
    let free = Level { unordered: true, ..level(1) };
    for (next, tail) in [(free, 2), (level(1), 1)] {
        let times = Times::new([
            entry("A", "{A[i]:0<=i<4}", vec![axis(0), level(0)], 2)?,
            entry("B", "{B[i]:0<=i<4}", vec![axis(0), next], tail)?,
        ]);
        assert!(matches!(times, Err(Error::Invalid(_))));
    }
    Ok(())
}

#[test]
fn a_level_reads_only_its_own_coordinates_and_parameters() -> Result<()> {
    let outer = Level { value: LoopIndex::Outer(0).affine(), ..level(0) };
    let halved = Level { divisor: 0.into(), ..axis(0) };
    for wrong in [outer, axis(1), halved] {
        assert!(matches!(entry("A", "{A[i]:0<=i<4}", vec![wrong], 1), Err(Error::Invalid(_))));
    }
    let shifted = axis(0).value + Affine::parameter(nm("N"));
    let read = entry("A", "{A[i]:0<=i<4}", vec![Level { value: shifted, ..level(0) }], 1)?;
    assert_eq!((read.tail(), read.path()), (1, vec![]));
    Ok(())
}

fn check_emitted(mut code: String) -> Result<()> {
    code.push_str(
        r#"
fn main() {
    for n in [-4, -2, 0, 7] {
        let mut got = vec![];
        run(&std::collections::BTreeMap::from([("N".to_owned(), n)]), |name, i| {
            assert_eq!(name, "A");
            got.push(i[0]);
        }).unwrap();
        let mut expected: Vec<_> = (-3..n).collect();
        expected.sort_by_key(|i| i.rem_euclid(2));
        assert_eq!(got, expected);
    }
}
"#,
    );
    run(&compile("occurrences", &code)?, &[])?;
    Ok(())
}
