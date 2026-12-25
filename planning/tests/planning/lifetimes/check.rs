//! Concrete retention checks through the public API.
//!
//! Every check uses one fixed clock and one parameter binding. A `Fits` or
//! `Exceeds` result is evidence for that execution only.
use crate::lifetimes::layout::Layout;
use crate::{controlled, nm, rel};
use icosa::{
    Error, Int, Name, Point, Problem, Relation, Request, Result, Set, Values,
    runtime::{Limit, Work},
    schedule::{Reuse, ReuseCheck, Times, last_reader_orders},
};
use icosa_planning::retention::{Cut, Overrun, Peak, Retention, RetentionCheck};

const MIB: u128 = 1 << 20;
const GIB: u128 = 1 << 30;

/// A pool as `(name, allocations, capacity)`.
type PoolSpec<'a> = (&'a str, &'a str, Option<u128>);

fn pools(specs: &[PoolSpec<'_>]) -> Result<Vec<(Name, Set, Option<u128>)>> {
    specs.iter().map(|&(name, set, capacity)| Ok((nm(name), set.parse()?, capacity))).collect()
}

/// The values are the acquired values.
fn layout(
    acquires: &str,
    holds: &str,
    backing: &str,
    bytes: &str,
    specs: &[PoolSpec<'_>],
) -> Result<Layout> {
    let acquires = rel(acquires)?;
    Ok(Layout {
        values: acquires.range()?,
        acquires,
        holds: rel(holds)?,
        backing: rel(backing)?,
        bytes: rel(bytes)?,
        pools: pools(specs)?,
    })
}

fn retention(case: &Layout, clock: &str) -> Result<Retention> {
    case.at(&clock.parse()?)
}

fn check(case: &Layout, clock: &str) -> Result<RetentionCheck> {
    retention(case, clock)?.check(&Values::new(), 1, 64)
}

fn at(name: &str, index: i64) -> Point {
    Point::new(name, [index])
}

/// An empty cut stands for a pool without allocations.
fn peak(pool: &str, cut: &[i64], logical: u128, physical: u128) -> Peak {
    let cut = cut.iter().copied().map(Int::from).collect::<Vec<_>>();
    let cut = (!cut.is_empty()).then_some(Cut::Time(cut));
    Peak { pool: pool.into(), parameters: Values::new(), cut, logical, physical }
}

fn exceeds(check: RetentionCheck) -> Overrun {
    match check {
        RetentionCheck::Exceeds(violation) => *violation,
        other => panic!("expected a violation, got {other:?}"),
    }
}

/// Retained allocations with their sizes, in reported order.
fn retained(violation: &Overrun) -> Vec<(Point, u128)> {
    violation.retained.iter().map(|r| (r.allocation.clone(), r.bytes)).collect()
}

#[test]
fn a_small_view_retains_its_whole_block() -> Result<()> {
    let bytes = format!(
        "{{ Whole[0] -> [{big}]; Block[0] -> [{big}]; View[0] -> [{view}]; \
         Tmp[0] -> [{tmp}]; Buf[0] -> [{tmp}] }}",
        big = 4 * GIB,
        view = 64 * MIB,
        tmp = 32 * MIB,
    );
    let case = |capacity: Option<u128>| {
        layout(
            "{ Load[0] -> Whole[0]; Slice[0] -> View[0]; Use[0] -> Tmp[0] }",
            "{ Slice[0] -> Whole[0]; Use[0] -> View[0] }",
            "{ Whole[0] -> Block[0]; View[0] -> Block[0]; Tmp[0] -> Buf[0] }",
            &bytes,
            &[("hbm", "{ Block[0]; Buf[0] }", capacity)],
        )
    };
    let clock = "{ Load[0] -> [0]; Slice[0] -> [1]; Use[0] -> [3] }";
    // The whole value is dead after the slice, but the 64 MiB view pins its 4 GiB block.
    let last = peak("hbm", &[3], 96 * MIB, 4 * GIB + 32 * MIB);
    assert_eq!(check(&case(None)?, clock)?, RetentionCheck::Fits(vec![last.clone()]));
    let violation = exceeds(check(&case(Some(2 * GIB))?, clock)?);
    assert_eq!(
        (&violation.peak, violation.capacity, violation.excess),
        (&last, 2 * GIB, 2 * GIB + 32 * MIB)
    );
    assert_eq!(retained(&violation), [(at("Block", 0), 4 * GIB), (at("Buf", 0), 32 * MIB)]);
    assert_eq!(violation.retained[0].holders, [at("Use", 0)]);
    Ok(())
}

const HBM: &str = "{ SrcBuf[0]; ActBuf[0]; TmpBuf[0] }";
const HOST: &str = "{ DstBuf[0] }";
const SENT: &str = "{ Compute[0] -> [0]; Send[0] -> [1]; Next[0] -> [2]; Done[0] -> [3]; \
                    Free[0] -> [4]; Use[0] -> [5] }";

// Send reads the source at step 1 and reserves the host destination. When
// `pending`, the source stays held until the caller-supplied completion at
// step 3. Next defines an activation and a scratch value. Free releases the
// destination.
fn transfer(pending: bool, specs: &[PoolSpec<'_>]) -> Result<Layout> {
    let done = if pending { "Done[0] -> Src[0];" } else { "" };
    layout(
        "{ Compute[0] -> Src[0]; Send[0] -> Dst[0]; Next[0] -> Act[0]; Next[0] -> Tmp[0] }",
        &format!(
            "{{ Send[0] -> Src[0]; {done} Done[0] -> Dst[0]; Free[0] -> Dst[0]; Use[0] -> Act[0] }}"
        ),
        "{ Src[0] -> SrcBuf[0]; Act[0] -> ActBuf[0]; \
         Tmp[0] -> TmpBuf[0]; Dst[0] -> DstBuf[0] }",
        "{ Src[0] -> [100]; SrcBuf[0] -> [100]; Act[0] -> [120]; ActBuf[0] -> [120]; \
         Tmp[0] -> [50]; TmpBuf[0] -> [50]; Dst[0] -> [100]; DstBuf[0] -> [100] }",
        specs,
    )
}

#[test]
fn pending_transfer_completion_pins_its_source() -> Result<()> {
    let specs = [("hbm", HBM, Some(240)), ("host", HOST, None)];
    let host = peak("host", &[1], 100, 100);
    let started = check(&transfer(false, &specs)?, SENT)?;
    assert_eq!(started, RetentionCheck::Fits(vec![peak("hbm", &[2], 170, 170), host]));
    let violation = exceeds(check(&transfer(true, &specs)?, SENT)?);
    assert_eq!((&violation.peak, violation.excess), (&peak("hbm", &[2], 270, 270), 30));
    assert_eq!(
        retained(&violation),
        [(at("ActBuf", 0), 120), (at("SrcBuf", 0), 100), (at("TmpBuf", 0), 50)]
    );
    let holders: Vec<_> = violation.retained.iter().map(|r| r.holders.clone()).collect();
    assert_eq!(holders[..2], [vec![at("Use", 0)], vec![at("Done", 0)]]);
    Ok(())
}

#[test]
fn the_first_pool_over_capacity_in_caller_order_is_reported() -> Result<()> {
    for (specs, pool, excess) in [
        ([("hbm", HBM, Some(240)), ("host", HOST, Some(64))], "hbm", 30),
        ([("host", HOST, Some(64)), ("hbm", HBM, Some(240))], "host", 36),
    ] {
        let violation = exceeds(check(&transfer(true, &specs)?, SENT)?);
        assert_eq!((violation.peak.pool, violation.excess), (Name::from(pool), excess));
    }
    Ok(())
}

/// The completion hold that extends retention is also a competing reader
/// for an in-place update of the source.
#[test]
fn pending_completion_competes_for_the_last_read() -> Result<()> {
    let case = transfer(true, &[("hbm", HBM, None), ("host", HOST, None)])?;
    let versions: Set = "{ Src[0] }".parse()?;
    let competing = case.holds.then(&versions.identity()?)?;
    let orders = last_reader_orders(&"{ Update[0] -> Src[0] }".parse()?, &competing, &versions)?;
    assert!(orders.is_equal(&"{ Send[0] -> Update[0]; Done[0] -> Update[0] }".parse()?)?);
    for (update, safe) in [(2, false), (6, true)] {
        let clock = format!("{{ Send[0] -> [1]; Done[0] -> [3]; Update[0] -> [{update}] }}");
        let order = Times::from_maps([&clock.parse::<Relation>()?])?;
        assert_eq!(order.guarantees(&orders)?, safe, "{clock}");
    }
    Ok(())
}

// Fwd defines two outputs. Head reads both, the optional Tail reads Act again.
fn fanout(tail: &str) -> Result<RetentionCheck> {
    let case = layout(
        "{ Fwd[0] -> Act[0]; Fwd[0] -> Stats[0]; Mid[0] -> Tmp[0] }",
        &format!("{{ Head[0] -> Act[0]; Head[0] -> Stats[0]{tail} }}"),
        "{ Act[0] -> ActBuf[0]; Stats[0] -> StatsBuf[0]; Tmp[0] -> TmpBuf[0] }",
        "{ Act[0] -> [10]; ActBuf[0] -> [10]; Stats[0] -> [2]; StatsBuf[0] -> [2]; \
         Tmp[0] -> [8]; TmpBuf[0] -> [8] }",
        &[("hbm", "{ ActBuf[0]; StatsBuf[0]; TmpBuf[0] }", Some(17))],
    )?;
    check(&case, "{ Fwd[0] -> [0]; Head[0] -> [1]; Mid[0] -> [2]; Tail[0] -> [3] }")
}

#[test]
fn fanout_lives_until_its_last_reader() -> Result<()> {
    // Steps 0 and 1 tie at 12 bytes. The earliest cut is reported.
    assert_eq!(fanout("")?, RetentionCheck::Fits(vec![peak("hbm", &[0], 12, 12)]));
    let violation = exceeds(fanout("; Tail[0] -> Act[0]")?);
    assert_eq!((&violation.peak, violation.excess), (&peak("hbm", &[2], 18, 18), 1));
    assert_eq!(retained(&violation), [(at("ActBuf", 0), 10), (at("TmpBuf", 0), 8)]);
    assert_eq!(violation.retained[0].holders, [at("Tail", 0)]);
    Ok(())
}

#[test]
fn aliases_keep_their_allocation_through_gaps() -> Result<()> {
    let case = layout(
        "{ Pa[0] -> ViewA[0]; Pb[0] -> ViewB[0]; Px[0] -> X[0] }",
        "{ Ra[0] -> ViewA[0]; Rb[0] -> ViewB[0] }",
        "{ ViewA[0] -> Block[0]; ViewB[0] -> Block[0]; X[0] -> XBuf[0] }",
        "{ ViewA[0] -> [40]; ViewB[0] -> [60]; Block[0] -> [100]; X[0] -> [10]; XBuf[0] -> [10] }",
        &[("hbm", "{ Block[0]; XBuf[0] }", None)],
    )?;
    let clock = "{ Pa[0] -> [0]; Ra[0] -> [1]; Px[0] -> [2]; Pb[0] -> [3]; Rb[0] -> [4] }";
    // No view is live at step 2, yet the block stays reserved between them.
    assert_eq!(check(&case, clock)?, RetentionCheck::Fits(vec![peak("hbm", &[2], 10, 110)]));
    Ok(())
}

#[test]
fn a_legal_order_can_fit_the_pool_and_still_overwrite_an_unread_value() -> Result<()> {
    let problem = Problem::from_dependencies(
        "{ W[0]; W[1]; R[0] }".parse()?,
        "{ W[0] -> R[0]; W[0] -> W[1] }".parse()?,
    )?;
    let case = layout(
        "{ W[i] -> W[i] : 0<=i<=1 }",
        "{ R[0] -> W[0] }",
        "{ W[i] -> Buf[] : 0<=i<=1 }",
        "{ W[i] -> [64]; Buf[] -> [64] }",
        &[("device", "{ Buf[] }", Some(64))],
    )?;
    let reuse = Reuse {
        writes: &case.values,
        cells: &case.backing,
        reads: &case.holds,
        in_place: &Relation::default(),
        cleanups: &[],
    };
    let reused = |text: &str| -> Result<ReuseCheck> {
        let clock: Relation = text.parse()?;
        problem.check_order(&clock.lex_less_than(&clock)?)?;
        let RetentionCheck::Fits(peaks) = check(&case, text)? else { panic!("expected a fit") };
        assert_eq!(peaks[0].physical, 64);
        Times::from_maps([&clock])?.check_reuse(&reuse)
    };
    let safe = reused("{ W[0] -> [0]; R[0] -> [1]; W[1] -> [2] }")?;
    assert!(matches!(safe, ReuseCheck::Safe { .. }));
    let early = reused("{ W[0] -> [0]; W[1] -> [1]; R[0] -> [2] }")?;
    let ReuseCheck::ReadConflict(witness) = early else { panic!("expected a read conflict") };
    assert_eq!((witness.before, witness.after), (at("R", 0), at("W", 1)));
    Ok(())
}

#[test]
fn ties_on_the_checked_prefix_overlap() -> Result<()> {
    let case = layout(
        "{ P[0] -> X[0]; Q[0] -> Y[0]; S[0] -> Z[0]; T[0] -> W[0] }",
        "-",
        "{ X[0] -> XB[0]; Y[0] -> YB[0]; Z[0] -> ZB[0]; W[0] -> WB[0] }",
        "{ X[0] -> [30]; XB[0] -> [30]; Y[0] -> [50]; YB[0] -> [50]; \
         Z[0] -> [30]; ZB[0] -> [30]; W[0] -> [30]; WB[0] -> [30] }",
        &[("hbm", "{ XB[0]; YB[0]; ZB[0]; WB[0] }", Some(70))],
    )?;
    let clock = "{ P[0] -> [0,0]; Q[0] -> [0,1]; S[0] -> [1,0]; T[0] -> [1,0] }";
    let retention = retention(&case, clock)?;
    assert_eq!(retention.depth(), 2);
    // Scratch values live only at their own step. S and T tie on the full clock.
    let full = retention.check(&Values::new(), 2, 64)?;
    assert_eq!(full, RetentionCheck::Fits(vec![peak("hbm", &[1, 0], 60, 60)]));
    // On the first coordinate, P and Q are simultaneous.
    let violation = exceeds(retention.check(&Values::new(), 1, 64)?);
    assert_eq!((&violation.peak, violation.excess), (&peak("hbm", &[0], 80, 80), 10));
    Ok(())
}

const BASE_CLOCK: &str = "{ P[0] -> [0]; Q[0] -> [1]; R[0] -> [2] }";

fn base() -> Result<Layout> {
    layout(
        "{ P[0] -> A[0]; Q[0] -> B[0] }",
        "{ R[0] -> A[0] }",
        "{ A[0] -> M[0]; B[0] -> M[1] }",
        "{ A[0] -> [4]; B[0] -> [4]; M[i] -> [4] : 0 <= i <= 1 }",
        &[("p", "{ M[0] }", None), ("q", "{ M[1] }", None)],
    )
}

fn edit(mut case: Layout, field: &str, text: &str) -> Result<Layout> {
    match field {
        "values" => case.values = text.parse()?,
        "acquires" => case.acquires = rel(text)?,
        "holds" => case.holds = rel(text)?,
        "backing" => case.backing = rel(text)?,
        "bytes" => case.bytes = rel(text)?,
        _ => unreachable!("{field}"),
    }
    Ok(case)
}

#[test]
fn malformed_mappings_are_invalid() -> Result<()> {
    let fits = RetentionCheck::Fits(vec![peak("p", &[0], 4, 4), peak("q", &[1], 4, 4)]);
    assert_eq!(check(&base()?, BASE_CLOCK)?, fits);
    let edits = [
        ("backing", "{ A[0] -> M[0]; A[0] -> M[1]; B[0] -> M[1] }"),
        ("values", "{ A[0]; B[0]; C[0] }"),
        ("values", "[cut0] -> { A[0]; B[0] }"),
        ("acquires", "{ P[0] -> A[0] }"),
        ("acquires", "{ P[0] -> A[0]; Q[0] -> A[0]; Q[0] -> B[0] }"),
        ("holds", "{ R[0] -> C[0] }"),
        ("bytes", "{ A[0] -> [4]; B[0] -> [4]; M[0] -> [4] }"),
        ("bytes", "{ A[0] -> [4]; A[0] -> [5]; B[0] -> [4]; M[i] -> [4] : 0 <= i <= 1 }"),
        ("bytes", "{ A[0] -> [-4]; B[0] -> [4]; M[i] -> [4] : 0 <= i <= 1 }"),
    ];
    for (field, text) in edits {
        let result = retention(&edit(base()?, field, text)?, BASE_CLOCK);
        assert!(matches!(result, Err(Error::Invalid(_))), "{field} {text}");
    }
    Ok(())
}

#[test]
fn malformed_pools_and_clocks_are_invalid() -> Result<()> {
    let layouts: [&[PoolSpec<'_>]; 4] = [
        &[("p", "{ M[0]; M[1] }", None), ("q", "{ M[1] }", None)],
        &[("p", "{ M[0] }", None)],
        &[("p", "{ M[0]; M[2] }", None), ("q", "{ M[1] }", None)],
        &[("p", "{ M[0] }", None), ("p", "{ M[1] }", None)],
    ];
    for layout in layouts {
        let mut case = base()?;
        case.pools = pools(layout)?;
        assert!(matches!(retention(&case, BASE_CLOCK), Err(Error::Invalid(_))), "{layout:?}");
    }
    for clock in [
        "{ P[0] -> [0]; P[0] -> [5]; Q[0] -> [1]; R[0] -> [2] }",
        "{ P[0] -> [0]; Q[0] -> [1, 0]; R[0] -> [2] }",
        "[cut0] -> { P[0] -> [0]; Q[0] -> [1]; R[0] -> [2] }",
    ] {
        assert!(matches!(retention(&base()?, clock), Err(Error::Invalid(_))), "{clock}");
    }
    Ok(())
}

#[test]
fn a_hold_before_its_acquire_is_invalid() -> Result<()> {
    let case = base()?;
    let tied = retention(&case, "{ P[0] -> [1]; Q[0] -> [1]; R[0] -> [1] }")?;
    assert_eq!(tied.missing(), None);
    // The second clock ties on the first coordinate but reverses on the full clock.
    for clock in [
        "{ P[0] -> [1]; Q[0] -> [1]; R[0] -> [0] }",
        "{ P[0] -> [0,1]; Q[0] -> [0,0]; R[0] -> [0,0] }",
    ] {
        assert!(matches!(retention(&case, clock), Err(Error::Invalid(_))), "{clock}");
    }
    Ok(())
}

#[test]
fn an_event_without_a_clock_is_reported_not_counted() -> Result<()> {
    for (clock, event) in
        [("{ P[0] -> [0]; R[0] -> [2] }", "Q"), ("{ P[0] -> [0]; Q[0] -> [1] }", "R")]
    {
        let retention = retention(&base()?, clock)?;
        assert_eq!(retention.missing(), Some(&at(event, 0)));
        assert!(matches!(retention.live(1), Err(Error::Invalid(_))), "{clock}");
        let check = retention.check(&Values::new(), 1, 64)?;
        assert_eq!(check, RetentionCheck::MissingClock(at(event, 0)));
    }
    Ok(())
}

const STREAM: &str = "[N] -> { P[i] -> [2i] : 0 <= i < N; R[i] -> [2i + 2] : 0 <= i < N }";

// Each value lives from its producer to the next step's reader, so two
// values overlap at every even step after the first. Bytes cover extras.
fn stream() -> Result<Layout> {
    layout(
        "[N] -> { P[i] -> A[i] : 0 <= i < N }",
        "[N] -> { R[i] -> A[i] : 0 <= i < N }",
        "[N] -> { A[i] -> M[i] : 0 <= i < N }",
        "{ A[i] -> [8] : i >= 0; M[i] -> [8] : i >= 0 }",
        &[("hbm", "[N] -> { M[i] : 0 <= i < N }", Some(16))],
    )
}

fn n(value: i64) -> Values {
    Values::from([("N".into(), value.into())])
}

fn bound(mut peak: Peak, parameters: Values) -> Peak {
    peak.parameters = parameters;
    peak
}

#[test]
fn parametric_storage_is_checked_at_one_binding() -> Result<()> {
    let retention = retention(&stream()?, STREAM)?;
    assert_eq!((retention.depth(), retention.missing()), (1, None));
    // A peak equal to the capacity fits.
    let window = bound(peak("hbm", &[2], 16, 16), n(8));
    assert_eq!(retention.check(&n(8), 1, 64)?, RetentionCheck::Fits(vec![window]));
    let empty = bound(peak("hbm", &[], 0, 0), n(0));
    assert_eq!(retention.check(&n(0), 1, 64)?, RetentionCheck::Fits(vec![empty]));
    let unbound = retention.check(&Values::new(), 1, 64);
    assert_eq!(unbound.as_ref().err().map(Error::name), Some("invalid_input"));
    for depth in [0, 2] {
        assert!(matches!(retention.check(&n(8), depth, 64), Err(Error::Invalid(_))), "{depth}");
    }
    assert!(matches!(retention.check(&n(8), 1, 2), Err(Error::Limit(_))));
    Ok(())
}

#[test]
fn a_zero_arity_clock_is_one_step() -> Result<()> {
    let case = layout(
        "{ P[] -> A[]; Q[] -> B[] }",
        "-",
        "{ A[] -> MA[]; B[] -> MB[] }",
        "{ A[] -> [3]; MA[] -> [3]; B[] -> [4]; MB[] -> [4] }",
        &[("hbm", "{ MA[]; MB[] }", None), ("spare", "{ }", Some(0))],
    )?;
    let retention = retention(&case, "{ P[] -> []; Q[] -> [] }")?;
    assert_eq!(retention.depth(), 0);
    let check = retention.check(&Values::new(), 0, 64)?;
    let hbm = Peak { cut: Some(Cut::Time(vec![])), ..peak("hbm", &[], 7, 7) };
    let peaks = vec![hbm, peak("spare", &[], 0, 0)];
    assert_eq!(check, RetentionCheck::Fits(peaks));
    assert!(matches!(retention.check(&Values::new(), 1, 64), Err(Error::Invalid(_))));
    Ok(())
}

#[test]
fn byte_overflow_is_invalid_not_a_fit() -> Result<()> {
    let half = 1u128 << 127;
    let case = layout(
        "{ P[0] -> A[0]; P[0] -> B[0] }",
        "-",
        "{ A[0] -> MA[0]; B[0] -> MB[0] }",
        &format!("{{ A[0] -> [{half}]; MA[0] -> [{half}]; B[0] -> [{half}]; MB[0] -> [{half}] }}"),
        &[("hbm", "{ MA[0]; MB[0] }", None)],
    )?;
    let result = check(&case, "{ P[0] -> [0] }");
    assert!(matches!(result, Err(Error::Invalid(_))), "{result:?}");
    Ok(())
}

#[test]
fn work_limits_and_cancellation_are_inconclusive() -> Result<()> {
    let case = stream()?;
    let (answer, full) = controlled(|| retention(&case, STREAM)?.check(&n(8), 1, 64))?;
    assert!(matches!(answer, RetentionCheck::Fits(_)));
    // 8 acquires and 8 holds.
    assert!(full.count(Work::MemoryEvent) >= 16);
    // The sweep itself charges, even with a prepared model.
    let retention = retention(&case, STREAM)?;
    let swept = Request::new(Some(0), None).run(|| retention.check(&n(8), 1, 64));
    assert!(matches!(swept, Err(Error::Limit(Limit::Work))), "{swept:?}");
    Ok(())
}
