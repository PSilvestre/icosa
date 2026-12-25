use crate::{nm, rel};
use OrderFailure::{MissingClock, Reversed, Unordered};
use icosa::{
    Error, Relation, Result, Set,
    schedule::{
        DonationCheck, Fork, OrderFailure, Reuse, ReuseCheck, StorageAnalysis, Times,
        last_reader_orders,
    },
};

const REUSE: &str = include_str!("../../docs/proofs/reuse.tsv");

fn times(clock: &str) -> Result<Times> {
    Times::from_maps([&rel(clock)?])
}

/// Leave two statements unordered where they agree on the first clock coordinate.
fn siblings(clock: &str, [a, b]: [&str; 2]) -> Result<Times> {
    let children = vec![vec![nm(a)], vec![nm(b)]];
    times(clock)?.forked(&[Fork { depth: 1, unordered: true, children }])
}

/// Owned inputs. The writer domain is the cell domain unless set explicitly.
struct Case {
    writes: Set,
    cells: Relation,
    reads: Relation,
    in_place: Relation,
    cleanups: Vec<(usize, Relation)>,
}

impl Case {
    fn new(cells: &str, reads: &str, in_place: &str, cleanups: &[(usize, &str)]) -> Result<Self> {
        let cells = rel(cells)?;
        Ok(Self {
            writes: cells.domain()?,
            cells,
            reads: rel(reads)?,
            in_place: rel(in_place)?,
            cleanups: cleanups.iter().map(|&(id, c)| Ok((id, rel(c)?))).collect::<Result<_>>()?,
        })
    }
    fn reuse(&self) -> Reuse<'_> {
        Reuse {
            writes: &self.writes,
            cells: &self.cells,
            reads: &self.reads,
            in_place: &self.in_place,
            cleanups: &self.cleanups,
        }
    }
    fn check(&self, clock: &str) -> Result<ReuseCheck> {
        times(clock)?.check_reuse(&self.reuse())
    }
    /// Derived obligations must agree with the direct check on a serial clock.
    fn agrees(&self, clock: &str, cell_order: &str) -> Result<bool> {
        let required = self.reuse().required_orders(&cell_order.parse()?)?;
        let safe = matches!(self.check(clock)?, ReuseCheck::Safe { .. });
        assert_eq!(times(clock)?.guarantees(&required)?, safe, "{clock}");
        Ok(safe)
    }
}

/// Exact same-cell comparison must survive a wide affine clock without
/// expanding it into a Presburger order.
#[test]
fn wide_affine_clock_keeps_exact_reuse() -> Result<()> {
    let case = Case::new(
        "{ W[i,j,k] -> S[0] : 0 <= i < 25 and 0 <= j < 16 and 0 <= k < 32 }",
        "-",
        "-",
        &[],
    )?;
    let injective = "{ W[i,j,k] -> [22,i,1,1+3j+4k,0,2+j,0,1,5,1,2,0,0,0] }";
    assert!(matches!(case.check(injective)?, ReuseCheck::Safe { .. }));
    // Without `2+j`, writes such as (i,4,0) and (i,0,3) tie at `1+3j+4k`.
    let tied = "{ W[i,j,k] -> [22,i,1,1+3j+4k,0,2,0,1,5,1,2,0,0,0] }";
    assert!(matches!(case.check(tied)?, ReuseCheck::UnorderedWrites { .. }));
    Ok(())
}

/// Split `{ F[7] -> W[0]; F[8] -> W[0] }` into cleanups keyed by `F` index.
fn cleanups(text: &str) -> Vec<(usize, String)> {
    let inner = text.trim_matches(|c| c == '{' || c == '}' || c == ' ');
    inner
        .split(';')
        .filter(|_| text != "-")
        .map(|pair| {
            let id = pair.trim().strip_prefix("F[").and_then(|r| r.split(']').next()).unwrap();
            (id.parse().unwrap(), format!("{{ {pair} }}"))
        })
        .collect()
}

/// Check one fixture row. The writes are the `W` instances of its clock.
fn fixture(row: &str) -> Result<()> {
    let fields: Vec<&str> = row.split('\t').collect();
    let [case, clock, cells, reads, in_place, cleanup, safe, release] = fields[..] else {
        panic!("{row}")
    };
    let owned = cleanups(cleanup);
    let pairs: Vec<(usize, &str)> = owned.iter().map(|(id, c)| (*id, c.as_str())).collect();
    let mut input = Case::new(cells, reads, in_place, &pairs)?;
    input.writes = clock.parse::<Relation>()?.domain()?.intersection(&"{ W[i] }".parse()?)?;
    match (input.check(clock)?, case) {
        (ReuseCheck::Safe { cleanups }, _) => {
            assert_eq!(safe, "true", "{case}");
            let ids: Vec<String> = cleanups.iter().map(usize::to_string).collect();
            assert_eq!(if ids.is_empty() { "-".into() } else { ids.join(",") }, release, "{case}");
        }
        (ReuseCheck::UnorderedWrites(w), "unordered_writers") => {
            assert_eq!(w.reason, Unordered);
        }
        (ReuseCheck::ReadConflict(_), "window_four" | "no_exemption" | "pending_send") => {}
        (other, _) => panic!("{case} {other:?}"),
    }
    if case != "unordered_writers" {
        assert_eq!(input.agrees(clock, "{ W[i] -> W[j] : i < j }")?, safe == "true", "{case}");
    }
    Ok(())
}

#[test]
fn reuse_fixtures() -> Result<()> {
    let mut rows = REUSE.lines();
    assert_eq!(rows.next(), Some("case\tclock\tcells\treads\tin_place\tcleanup\tsafe\trelease"));
    assert_eq!(rows.clone().count(), 7);
    rows.try_for_each(fixture)?;
    Ok(())
}

#[test]
fn finite_cells_require_only_immediate_successors() -> Result<()> {
    let input = Case::new("{ W[i] -> S[0] : 0<=i<=2 }", "{ R[0] -> W[0] }", "-", &[])?;
    let required = input.reuse().required_orders(&"{ W[i] -> W[j] : i < j }".parse()?)?;
    let sparse = "{ W[0] -> W[1]; W[1] -> W[2]; R[0] -> W[1] }".parse()?;
    assert!(required.is_equal(&sparse)?, "{required:?}");
    Ok(())
}

#[test]
fn unbounded_cells_keep_orders_without_an_immediate_predecessor() -> Result<()> {
    // B[0] follows every A[i], so no A[i] immediately precedes it.
    let input = Case::new("{ A[i] -> S[0] : i>=0; B[0] -> S[0] }", "-", "-", &[])?;
    let order = "{ A[i] -> A[j] : 0<=i<j; A[i] -> B[0] : i>=0 }".parse()?;
    let required = input.reuse().required_orders(&order)?;
    assert!("{ A[0] -> B[0] }".parse::<Relation>()?.is_subset(&required)?, "{required:?}");
    Ok(())
}

#[test]
fn in_place_exemption_covers_only_the_named_value() -> Result<()> {
    let reads = "{ W[2] -> W[0]; W[2] -> W[1] }";
    let input = Case::new("{ W[i] -> S[0] : 0<=i<=2 }", reads, "{ W[2] -> W[1] }", &[])?;
    let clock = "{ W[i] -> [i] : 0<=i<=2 }";
    assert!(matches!(input.check(clock)?, ReuseCheck::ReadConflict(_)));
    assert!(!input.agrees(clock, "{ W[i] -> W[j] : i < j }")?);
    Ok(())
}

#[test]
fn exemptions_are_scoped_to_the_exact_instruction() -> Result<()> {
    let clock = "{ W[i] -> [2i] : 0<=i<=2; U[1] -> [2] }";
    let one = "{ W[i] -> S[0] : 0<=i<=2 }";
    let distinct = Case::new(one, "{ U[1] -> W[0] }", "{ U[1] -> W[0] }", &[])?;
    let ReuseCheck::ReadConflict(w) = distinct.check(clock)? else { panic!("distinct port") };
    assert_eq!(
        (w.reason, w.before.space.name(), w.after.space.name()),
        (Unordered, nm("U"), nm("W"))
    );
    let later = Case::new(one, "{ W[1] -> W[0]; W[2] -> W[0] }", "{ W[1] -> W[0] }", &[])?;
    assert!(matches!(later.check(clock)?, ReuseCheck::ReadConflict(_)));
    let ring = Case::new("{ W[i] -> S[i mod 2] : 0<=i<=2 }", "{ W[2] -> W[0] }", "-", &[])?;
    assert!(matches!(ring.check(clock)?, ReuseCheck::ReadConflict(_)));
    // Cleanups get no exemption, even at their own writer. Caller order is kept.
    let free = [(9, "{ F[0] -> W[0] }"), (3, "{ W[1] -> W[0] }"), (2, "{ F[1] -> W[1] }")];
    let input = Case::new(one, "-", "-", &free)?;
    let clock = "{ W[i] -> [2i] : 0<=i<=2; F[i] -> [2i+1] : 0<=i<=1 }";
    let ReuseCheck::Safe { cleanups } = input.check(clock)? else { panic!("cleanups") };
    assert_eq!(cleanups, [9, 2]);
    Ok(())
}

#[test]
fn parametric_empty_and_missing_clocks() -> Result<()> {
    let clock = "[N] -> { W[i] -> [2i] : 0<=i<N; R[i] -> [2i+1] : 1<=i<N }";
    let reads = "[N] -> { R[i] -> W[i-1] : 1<=i<N }";
    let one = Case::new("[N] -> { W[i] -> S[0] : 0<=i<N }", reads, "-", &[])?;
    let ReuseCheck::ReadConflict(w) = one.check(clock)? else { panic!("one cell") };
    assert_eq!((w.reason, w.parameters.contains_key(&nm("N"))), (Reversed, true));
    let two = Case::new("[N] -> { W[i] -> S[i mod 2] : 0<=i<N }", reads, "-", &[])?;
    assert!(matches!(two.check(clock)?, ReuseCheck::Safe { .. }));
    for (case, safe) in [(&one, false), (&two, true)] {
        assert_eq!(case.agrees(clock, "[N] -> { W[i] -> W[j] : i < j }")?, safe);
    }
    let empty = Case::new("-", "-", "-", &[])?;
    let none = times("-")?.check_reuse(&empty.reuse())?;
    assert_eq!(none, ReuseCheck::Safe { cleanups: vec![] });
    let uncovered = Case::new("{ W[i] -> S[0] : 0<=i<=2 }", "-", "-", &[])?;
    assert!(matches!(uncovered.check("{ W[i] -> [i] : 0<=i<=1 }")?, ReuseCheck::MissingClock));
    let unread = Case::new("{ W[i] -> S[0] : 0<=i<=1 }", "{ R[0] -> W[0] }", "-", &[])?;
    let ReuseCheck::ReadConflict(w) = unread.check("{ W[i] -> [i] : 0<=i<=1 }")? else { panic!() };
    assert_eq!(w.reason, MissingClock);
    Ok(())
}

#[test]
fn tied_prefix_leaves_writes_unordered() -> Result<()> {
    let order = siblings("{ A[0] -> [0,0]; B[0] -> [0,1] }", ["A", "B"])?;
    let input = Case::new("{ A[0] -> S[0]; B[0] -> S[0] }", "-", "-", &[])?;
    let ReuseCheck::UnorderedWrites(w) = order.check_reuse(&input.reuse())? else { panic!() };
    assert_eq!(w.reason, Unordered);
    Ok(())
}

#[test]
fn read_and_cleanup_checks_follow_every_intermediate_writer_space() -> Result<()> {
    let clock = "{ A[] -> [0]; B[] -> [1]; C[i] -> [4+i]; R[] -> [4] }";
    let cells = "{ A[] -> S[1]; B[] -> S[0]; C[i] -> S[i] : 0<=i<=1 }";
    let first = "{ R[] -> A[] }";
    let both = "[N] -> { R[] -> A[]; R[] -> B[] : N=7 }";
    let releases = [(1, both), (2, first)];
    let input = Case::new(cells, first, "-", &releases)?;
    assert_eq!(input.check(clock)?, ReuseCheck::Safe { cleanups: vec![2] });
    let conflict = Case::new(cells, both, "-", &releases)?;
    let ReuseCheck::ReadConflict(w) = conflict.check(clock)? else { panic!() };
    assert_eq!(w.reason, Unordered);
    assert_eq!(w.parameters[&nm("N")], 7.into());
    assert_eq!(w.after.space.name(), nm("C"));
    assert_eq!(w.after.coordinates, [0.into()]);
    Ok(())
}

#[test]
fn access_validation_respects_output_guards_and_empty_spaces() -> Result<()> {
    let clock = "{ W[i] -> [i] }";
    let cells = "[N] -> { W[i] -> S[i] : 0<=i<N and i%2=0 }";
    let good = "[N] -> { R[i] -> W[2i] : 0<=2i<N; R[0] -> Other[0] : false }";
    let valid = Case::new(cells, good, "-", &[(8, good)])?;
    assert_eq!(valid.check(clock)?, ReuseCheck::Safe { cleanups: vec![8] });
    for bad in ["{ R[0] -> Other[0] }", "[N] -> { R[0] -> W[N] }", "{ R[0] -> W[1] }"] {
        let input = Case::new(cells, good, "-", &[(8, bad)])?;
        assert!(matches!(input.check(clock), Err(Error::Invalid(_))), "{bad}");
    }
    Ok(())
}

#[test]
fn malformed_reuse_inputs_are_invalid() -> Result<()> {
    let cells = "{ W[i] -> S[0] : 0<=i<=1 }";
    let order = times("{ W[i] -> [i] : 0<=i<=2; R[0] -> [3]; F[0] -> [4] }")?;
    let mut cases = vec![
        Case::new("{ W[0] -> S[i] : 0<=i<=1 }", "-", "-", &[])?,
        Case::new(cells, "{ R[0] -> W[5] }", "-", &[])?,
        Case::new(cells, "{ R[0] -> W[0] }", "{ R[0] -> W[1] }", &[])?,
        Case::new(cells, "-", "-", &[(1, "{ F[0] -> W[5] }")])?,
        Case::new(cells, "-", "-", &[(1, "{ F[0] -> W[0] }"), (1, "{ F[0] -> W[1] }")])?,
    ];
    let mut wide = Case::new(cells, "-", "-", &[])?;
    wide.writes = "{ W[i] : 0<=i<=2 }".parse()?;
    cases.push(wide);
    for case in &cases {
        assert!(matches!(order.check_reuse(&case.reuse()), Err(Error::Invalid(_))));
    }
    let three = Case::new("{ W[i] -> S[0] : 0<=i<=2 }", "-", "-", &[])?;
    for bad in ["{ W[0] -> W[1] }", "{ W[0] -> W[1]; W[1] -> W[2] }"] {
        let result = three.reuse().required_orders(&bad.parse()?);
        assert!(matches!(result, Err(Error::Invalid(_))), "{bad} {result:?}");
    }
    for cyclic in ["{ W[i] -> W[j] : i <= j }", "{ W[i] -> W[j] : i != j }"] {
        let result = three.reuse().required_orders(&cyclic.parse()?);
        assert!(matches!(result, Err(Error::Invalid(_) | Error::Cycle(_))), "{cyclic} {result:?}");
    }
    Ok(())
}

#[test]
fn donation_needs_every_competitor_before_the_last_reader() -> Result<()> {
    let candidate: Relation = "{ Update[0] -> Block[0] }".parse()?;
    let versions: Set = "{ Block[0] }".parse()?;
    let competing = "{ ViewRead[1] -> Block[0]; SendDone[2] -> Block[0] }".parse()?;
    let required = last_reader_orders(&candidate, &competing, &versions)?;
    assert!(required.is_equal(&"{ ViewRead[1] -> Update[0]; SendDone[2] -> Update[0] }".parse()?)?);
    let port = last_reader_orders(&candidate, &candidate, &versions)?;
    assert!(port.is_equal(&"{ Update[0] -> Update[0] }".parse()?)?);
    let n = |t: &str| format!("[N] -> {{ {t} : 0<=i<N }}").parse::<Relation>();
    let set: Set = "[N] -> { B[i] : 0<=i<N }".parse()?;
    let derived = last_reader_orders(&n("U[i] -> B[i]")?, &n("V[i] -> B[i]")?, &set)?;
    assert!(derived.is_equal(&n("V[i] -> U[i]")?)?);
    assert!(
        last_reader_orders(&Relation::default(), &Relation::default(), &Set::default())?
            .is_empty()?
    );
    let two: Set = "{ Block[i] : 0<=i<=1 }".parse()?;
    for (bad, versions) in [
        ("{ Update[0] -> Block[i] : 0<=i<=1 }", &two),
        ("{ Update[i] -> Block[0] : 0<=i<=1 }", &versions),
        ("{ Update[0] -> Block[0] }", &two),
        ("{ Update[0] -> Block[1] }", &versions),
    ] {
        let result = last_reader_orders(&bad.parse()?, &competing, versions);
        assert!(matches!(result, Err(Error::Invalid(_))), "{bad}");
    }
    Ok(())
}

#[test]
fn implicit_versions_distinguish_ineligible_candidates_from_empty_orders() -> Result<()> {
    let implicit = |candidate: &Relation, competing: &Relation| {
        let storage = StorageAnalysis::from_reads([(0, candidate), (1, competing)])?;
        let donation = storage.donation(0)?;
        donation.map(|donation| donation.required_orders(&Relation::default())).transpose()
    };
    let candidate = "{ Update[i] -> Block[i, 3] : 0 <= i <= 9 }".parse()?;
    let competing = "{ Read[i] -> Block[i, 3]; Read[i] -> Block[i, 4] }".parse()?;
    let versions = "{ Block[i, 3] : 0 <= i <= 9 }".parse()?;
    let orders = controlled(|| implicit(&candidate, &competing))?.unwrap();
    assert!(orders.is_equal(&"{ Read[i] -> Update[i] : 0 <= i <= 9 }".parse()?)?);
    assert!(orders.is_equal(&last_reader_orders(&candidate, &competing, &versions)?)?);
    let extra = "{ Block[i, 3] : 0 <= i <= 10 }".parse()?;
    assert!(matches!(last_reader_orders(&candidate, &competing, &extra), Err(Error::Invalid(_))));

    for bad in ["{ U[0] -> A[0]; U[0] -> B[0] }", "{ U[0] -> A[0]; V[0] -> A[0] }"] {
        assert!(implicit(&bad.parse()?, &competing)?.is_none());
    }
    let empty = Relation::default();
    assert!(last_reader_orders(&empty, &competing, &Set::default())?.is_empty()?);
    assert!(implicit(&candidate, &empty)?.unwrap().is_empty()?);
    Ok(())
}

/// Check an operation that charges work.
fn controlled<T: std::fmt::Debug>(operation: impl Fn() -> Result<T>) -> Result<T> {
    let (answer, full) = crate::controlled(operation)?;
    assert!(full.total() > 0);
    Ok(answer)
}

#[test]
fn work_limits_and_cancellation_are_inconclusive() -> Result<()> {
    let input = Case::new("{ W[i] -> S[i mod 4] : 0<=i<=4 }", "{ R[0] -> W[0] }", "-", &[])?;
    let clock = "{ W[i] -> [2i] : 0<=i<=4; R[0] -> [9] }";
    let check = controlled(|| input.check(clock))?;
    assert!(matches!(check, ReuseCheck::ReadConflict(_)));
    controlled(|| input.reuse().required_orders(&"{ W[i] -> W[j] : i < j }".parse()?))?;
    Ok(())
}

#[test]
fn donation_subtracts_only_proved_pairs_and_rechecks_the_full_schedule() -> Result<()> {
    let versions: Set = "[N] -> { Block[i]: 0<=i<N; Other[] }".parse()?;
    let update = rel("[N] -> { U[i]->Block[i]: 1<=i<N }")?;
    let alias = rel("[N] -> { View[i]->Block[i]: 0<=i<N }")?;
    let send = rel("[N] -> { Done[]->Block[2]: N>=3; Done[]->Other[] }")?;
    let reads = [("update", &update), ("alias", &alias), ("completion", &send)];
    let storage = StorageAnalysis::new(&versions, reads)?;
    let candidate = storage.donation("update")?.unwrap();
    let direct = rel("{ View[i]->U[i]: i<=3 }")?;
    let remaining = candidate.required_orders(&direct)?;
    let expected = rel("[N] -> { View[i]->U[i]: 4<=i<N; Done[]->U[2]: N>=3 }")?;
    assert!(remaining.is_equal(&expected)?);
    let late = times("{ View[i]->[3-i]; Done[]->[-1]; U[i]->[i] }")?;
    assert!(late.guarantees(&remaining)?);
    let DonationCheck::Conflict(witness) = candidate.check(&late)? else {
        panic!("a previously subtracted edge is reversed")
    };
    assert_eq!(witness.reason, Reversed);
    assert_eq!(witness.before.space.name(), nm("View"));
    assert!(witness.parameters.contains_key(&nm("N")));
    let legal = times("{ View[i]->[0]; Done[]->[0]; U[i]->[1] }")?;
    assert_eq!(candidate.check(&legal)?, DonationCheck::Safe);
    Ok(())
}

#[test]
fn coincident_ports_remain_competitors_and_aliases_follow_their_guards() -> Result<()> {
    let read = rel("{ U[i]->Left[i]:i>=0; U[i]->Right[i]:i<0 }")?;
    let alias = rel("{ V[i]->Left[i]; W[i]->Right[i] }")?;
    let other = rel("{ P[]->Other[] }")?;
    let storage = StorageAnalysis::from_reads([(0, &read), (1, &alias), (2, &other)])?;
    for (id, winner, competing) in [(0, &read, &alias), (1, &alias, &read), (2, &other, &read)] {
        let expected = last_reader_orders(winner, competing, &winner.range()?)?;
        let donation = storage.donation(id)?.unwrap();
        assert!(donation.required_orders(&Relation::default())?.is_equal(&expected)?);
    }
    let same = StorageAnalysis::from_reads([((7, 0), &read), ((7, 1), &read)])?;
    let donation = same.donation((7, 0))?.unwrap();
    let clock = times("{ U[i]->[i] }")?;
    let DonationCheck::Conflict(w) = donation.check(&clock)? else {
        panic!("a second port reads the same version")
    };
    assert_eq!(w.before, w.after);
    assert_eq!(w.reason, Reversed);
    Ok(())
}

#[test]
fn missing_clocks_and_unordered_readers_do_not_prove_donation() -> Result<()> {
    let update = rel("{ U[i]->B[i] : 0<=i<2 }")?;
    let view = rel("{ V[0]->B[0] }")?;
    let storage = StorageAnalysis::from_reads([(0, &update), (1, &view)])?;
    let donation = storage.donation(0)?.unwrap();
    for incomplete in ["{ V[i]->[0]; U[0]->[1] }", "{ U[i]->[1] }"] {
        let clock = times(incomplete)?;
        assert_eq!(donation.check(&clock)?, DonationCheck::MissingClock);
    }
    let serial = "{ V[i]->[i,0]; U[i]->[i,1] }";
    assert_eq!(donation.check(&times(serial)?)?, DonationCheck::Safe);
    let parallel = siblings(serial, ["V", "U"])?;
    let DonationCheck::Conflict(w) = donation.check(&parallel)? else {
        panic!("unordered siblings cannot establish last use")
    };
    assert_eq!(w.reason, Unordered);
    Ok(())
}

#[test]
fn malformed_inventory_and_ineligible_donations_are_distinct() -> Result<()> {
    let versions = "{ B[0] }".parse()?;
    let read = rel("{ U[0]->B[1] }")?;
    assert!(matches!(StorageAnalysis::new(&versions, [(0, &read)]), Err(Error::Invalid(_))));
    assert!(matches!(
        StorageAnalysis::from_reads([(0, &read), (0, &read)]),
        Err(Error::Invalid(_))
    ));
    let shared = rel("{ U[i]->B[0] }")?;
    let multiple = rel("{ U[]->B[0]; U[]->C[0] }")?;
    let empty = Relation::default();
    let storage = StorageAnalysis::from_reads([(0, &shared), (1, &multiple), (2, &empty)])?;
    assert!(matches!(storage.donation(4), Err(Error::Invalid(_))));
    for id in 0..3 {
        assert!(storage.donation(id)?.is_none());
    }
    Ok(())
}

#[test]
fn donation_propagates_request_failures_and_preserves_a_private_access() -> Result<()> {
    let read = rel("{ U[i]->B[i] }")?;
    let inventory = |n| StorageAnalysis::from_reads((0..n).map(|i| (i, &read)));
    controlled(|| inventory(128).map(drop))?;
    let storage = inventory(128)?;
    controlled(|| storage.donation(0))?;
    let private = inventory(1)?.donation(0)?.unwrap();
    assert!(private.required_orders(&Relation::default())?.is_empty()?);
    let clock = times("{ U[i]->[i] }")?;
    assert_eq!(private.check(&clock)?, DonationCheck::Safe);
    assert_eq!(private.check(&times("-")?)?, DonationCheck::MissingClock);
    Ok(())
}

#[test]
fn repeated_ports_need_one_order_per_pair() -> Result<()> {
    let pieces = (0..257).map(|i| format!("U[{i}]->B[{i}]")).collect::<Vec<_>>().join(";");
    let update = rel(&format!("{{ {pieces} }}"))?;
    let view = rel("{ V[i]->B[i] }")?;
    let reads = [(0, &update)].into_iter().chain((1..=257).map(|i| (i, &view)));
    let storage = StorageAnalysis::from_reads(reads)?;
    let donation = storage.donation(0)?.unwrap();
    let orders = donation.required_orders(&Relation::default())?;
    assert!(orders.is_equal(&last_reader_orders(&update, &view, &update.range()?)?)?);
    Ok(())
}
