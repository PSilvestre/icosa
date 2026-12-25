use icosa::schedule::conditional::{self, Conditional};
use icosa::schedule::{Band, Entry};
use icosa::{
    Accesses, Affine, Edit, Error, Problem, Relation, Result, Rule, Schedule, Solver,
    schedule::{AffineOptions, Level, LoopIndex, Notes, Reuse, ReuseCheck, Times},
};

/// One group of levels. Instances with equal times are unordered.
fn banded(p: &Problem, map: &str) -> Result<Schedule> {
    let map = map.parse::<Relation>()?.restrict_domain(p.domain())?;
    Schedule::new(p.clone(), Times::from_maps([&map])?, Notes::default())
}

#[test]
fn separate_condition_activates_only_adjacent_edges() -> Result<()> {
    let p: Problem = "domain={A[];B[];C[];D[]}".parse()?;
    let guards = [Conditional {
        tag: "protect".into(),
        condition: "{A[]->B[]}".parse()?,
        validity: "{B[]->C[];D[]->C[]}".parse()?,
    }];
    let wrong = banded(&p, "{A[]->[0];B[]->[2];C[]->[1];D[]->[3]}")?;
    assert!(
        matches!(conditional::check(&p,&wrong,&guards),Err(Error::Violation(w)) if w.rule == Some("protect".into()))
    );
    let equal = banded(&p, "{A[]->[2];B[]->[2];C[]->[1];D[]->[3]}")?;
    conditional::check(&p, &equal, &guards)?;
    let good = banded(&p, "{A[]->[0];B[]->[1];C[]->[2];D[]->[3]}")?;
    conditional::check(&p, &good, &guards)?;
    let solved = conditional::solve(&p, &Solver::Auto(AffineOptions::default()), &guards)?;
    let change = Edit::Split {
        path: vec![],
        depth: 0,
        filters: vec!["{A[]}".parse()?, "{C[]}".parse()?, "{B[];D[]}".parse()?],
        unordered: false,
    };
    assert!(solved.edit(&[change]).is_err());
    Schedule::from_map(p, &solved.schedule_map()?)?;
    Ok(())
}

#[test]
fn a_checked_conditional_schedule_prints_its_loops() -> Result<()> {
    let p: Problem = "domain={A[];B[];C[];D[]}".parse()?;
    let solver = Solver::default();
    // The first guard holds in the default order. The second one needs D before B.
    for (condition, validity, required) in
        [("{A[]->B[]}", "{B[]->C[]}", None), ("{A[]->D[]}", "{D[]->B[]}", Some("{D[]->B[]}"))]
    {
        let guards = [Conditional {
            tag: "protect".into(),
            condition: condition.parse()?,
            validity: validity.parse()?,
        }];
        let mut plain = p.clone();
        if let Some(pairs) = required {
            let rule = Rule::before("protect", pairs.parse()?);
            plain = Problem::new(p.domain().clone(), [rule])?;
        }
        let checked = conditional::solve(&p, &solver, &guards)?;
        assert!(checked.guarantees(&validity.parse()?)?);
        assert_eq!(checked.rust()?, plain.solve(&solver)?.rust()?);
    }
    Ok(())
}

/// A statement with its coordinates.
type Instance = (&'static str, [i64; 3]);

/// A[i,j,k] and B[i,j,k] share the levels [i, j], then run in any order to each other. C[i,j,k]
/// runs after both at [i, 0].
fn time((name, [i, j, k]): Instance) -> [i64; 5] {
    match name {
        "A" => [i, j, 0, 0, k],
        "B" => [i, j, 0, 1, k],
        _ => [i, 0, 1, j, k],
    }
}

/// The schedule that runs every instance at `time`. C notes its last two levels as one band or
/// as two.
fn forked(p: &Problem, joined: bool) -> Result<Schedule> {
    let level = |value| Level { value, divisor: 1.into(), unordered: false };
    let axis = |k| level(LoopIndex::Coordinate(k).affine());
    let child = |index: i64| level(Affine::constant(index));
    let entries = p.domain().spaces().map(|space| {
        let (levels, branches) = match space.name().to_string().as_str() {
            "C" => (vec![axis(0), child(0), child(1), axis(1), axis(2)], vec![2]),
            name => {
                let side = Level { unordered: true, ..child(i64::from(name == "B")) };
                (vec![axis(0), axis(1), child(0), side, axis(2)], vec![2, 3])
            }
        };
        Entry::new(space.clone(), p.domain(), levels, branches, 5)
    });
    let times = Times::new(entries.collect::<Result<Vec<_>>>()?)?;
    let mut bands = vec![(vec![], 0..2), (vec![0, 0], 4..5), (vec![0, 1], 4..5)];
    let cuts: &[usize] = if joined { &[3, 5] } else { &[3, 4, 5] };
    bands.extend(cuts.windows(2).map(|cut| (vec![1], cut[0]..cut[1])));
    let band = |(path, levels)| Band { path, levels, ..Band::default() };
    let notes = Notes { bands: bands.into_iter().map(band).collect(), ..Notes::default() };
    Schedule::new(p.clone(), times, notes)
}

#[test]
fn branches_and_unordered_sides_activate_the_edges_that_enumeration_finds() -> Result<()> {
    let points = "0<=i and 0<=j and 0<=k and i+j+k<=1";
    let domain = ["A", "B", "C"].map(|name| format!("{name}[i,j,k]:{points}")).join(";");
    let p = Problem::new(format!("{{{domain}}}").parse()?, [])?;
    let corners = [[0, 0, 0], [1, 0, 0], [0, 1, 0], [0, 0, 1]];
    let instances = ["A", "B", "C"].map(|name| corners.map(|point| (name, point))).concat();
    let all: Vec<(Instance, Instance)> =
        instances.iter().flat_map(|&a| instances.iter().map(move |&b| (a, b))).collect();
    let edges = |pairs: &[(Instance, Instance)]| -> Result<Relation> {
        let text = |(name, [i, j, k]): Instance| format!("{name}[{i},{j},{k}]");
        let pairs = pairs.iter().map(|&(a, b)| format!("{}->{}", text(a), text(b)));
        format!("{{{}}}", pairs.collect::<Vec<_>>().join(";")).parse()
    };
    let differ = |a: Instance, b: Instance| (0..5).find(|&at| time(a)[at] != time(b)[at]);
    let ordered = |a: Instance, b: Instance| {
        let sides = differ(a, b) == Some(3) && a.0 != "C";
        time(a) < time(b) && !sides
    };
    let [origin, i, j, k] = corners;
    // Each condition differs first on another kind of level.
    for (from, to) in [
        (("A", origin), ("A", i)),
        (("A", origin), ("A", j)),
        (("A", origin), ("C", origin)),
        (("A", origin), ("B", origin)),
        (("B", origin), ("B", k)),
        (("C", origin), ("C", k)),
        (("C", j), ("C", k)),
    ] {
        for joined in [false, true] {
            let schedule = forked(&p, joined)?;
            let cuts: &[usize] = match from.0 {
                "C" if joined => &[0, 2, 3],
                _ => &[0, 2, 3, 4],
            };
            let at = differ(from, to).unwrap();
            let start = *cuts.iter().rfind(|&&cut| cut <= at).unwrap();
            let activated = |&(a, b): &(Instance, Instance)| {
                (a == to || b == from) && time(a)[..start] == time(b)[..start]
            };
            // Only an edge that the schedule does not order shows whether it is active.
            let open = all.iter().copied().filter(|&(a, b)| a != b && !ordered(a, b));
            let (active, idle): (Vec<_>, Vec<_>) = open.partition(activated);
            assert_ne!(active, []);
            let check = |validity: &[(Instance, Instance)]| {
                let (condition, validity) = (edges(&[(from, to)])?, edges(validity)?);
                let guard = Conditional { tag: "protect".into(), condition, validity };
                conditional::check(&p, &schedule, &[guard])
            };
            check(&idle)?;
            for edge in active {
                let result = check(&[edge]);
                assert!(
                    matches!(result, Err(Error::Violation { .. })),
                    "{from:?} -> {to:?} activates {edge:?}: {result:?}"
                );
            }
        }
    }
    Ok(())
}

#[test]
fn exchanging_lifetimes_preserves_sources_and_visible_outputs() -> Result<()> {
    let p: Problem = "domain={W[0];W[1];R[0];R[1]}".parse()?;
    let map = "{W[i]->[2*i]:0<=i<=1;R[i]->[2*i+1]:0<=i<=1}".parse()?;
    let times = Times::from_maps([&map])?;
    let mut effects = Accesses {
        reads: "{R[i]->X[]:0<=i<=1}".parse()?,
        must_writes: "{W[i]->X[]:0<=i<=1}".parse()?,
        ..Accesses::default()
    };
    let facts = effects.analyze(p.domain(), &times)?;
    let swapped = banded(&p, "{W[i]->[-2*i];R[i]->[1-2*i]}")?;
    assert!(facts.check(&swapped).is_err());
    facts.check_reordering(&swapped, &p)?;
    let clobber = banded(&p, "{W[i]->[i];R[i]->[2+i]}")?;
    assert!(facts.check_reordering(&clobber, &p).is_err());
    effects.exit = "{X[]}".parse()?;
    assert!(effects.analyze(p.domain(), &times)?.check_reordering(&swapped, &p).is_err());
    let writes = effects.must_writes.domain()?;
    let reads = facts.raw().reverse();
    let layout = Reuse {
        writes: &writes,
        cells: &effects.must_writes,
        reads: &reads,
        in_place: &Relation::default(),
        cleanups: &[],
    };
    assert!(matches!(facts.check_layout(&map, &layout)?, ReuseCheck::Safe { .. }));
    let layout = Reuse { reads: &Relation::default(), ..layout };
    assert!(facts.check_layout(&map, &layout).is_err());
    Ok(())
}

#[test]
fn layout_keeps_entry_and_exit_values_live() -> Result<()> {
    let domain = "{W[];R[];Free[]}".parse()?;
    let map = "{W[]->[0];R[]->[1];Free[]->[2]}".parse()?;
    let accesses = Accesses {
        entry: "{X[]}".parse()?,
        exit: "{Y[]}".parse()?,
        must_writes: "{W[]->Y[]}".parse()?,
        reads: "{R[]->X[]}".parse()?,
        ..Accesses::default()
    };
    let facts = accesses.analyze(&domain, &Times::from_maps([&map])?)?;
    let layout = Reuse {
        writes: &accesses.must_writes.domain()?,
        cells: &"{W[]->X[]}".parse()?,
        reads: &Relation::default(),
        in_place: &Relation::default(),
        cleanups: &[],
    };
    assert!(facts.check_layout(&map, &layout).is_err());
    let layout = Reuse {
        cells: &accesses.must_writes,
        cleanups: &[(0, "{Free[]->W[]}".parse()?)],
        ..layout
    };
    assert!(facts.check_layout(&map, &layout).is_err());
    Ok(())
}
