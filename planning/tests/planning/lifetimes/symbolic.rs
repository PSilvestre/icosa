//! Symbolic live sets, live bytes and reserved bytes against hand-derived counts.
//!
//! In the window model, writer `W[i]` acquires an 8 MiB value `V[i]` at time
//! `i` and reader `R[i]` holds it at time `i + 1023`. A cut is inclusive on
//! both sides, so `V[i]` is live at cut `t` iff `t - 1023 <= i <= t`.
use crate::lifetimes::layout::Layout;
use icosa::{
    Error, Int, Name, Request, Result, Set, Values,
    algebra::PiecewisePolynomial,
    runtime::{Limit, Work},
};
use icosa_planning::retention::{Cut, Retention, RetentionCheck};
use std::str::FromStr;

const MIB8: u128 = 8 << 20;
const GIB8: u128 = 8 << 30;

/// One union whose pieces share a guard, e.g. `[N] -> { V[i] : 0 <= i < N }`.
fn scoped<T: FromStr<Err = Error>>(params: &str, pieces: &[&str], guard: &str) -> Result<T> {
    let body: Vec<String> = pieces.iter().map(|piece| format!("{piece} : {guard}")).collect();
    format!("[{params}] -> {{ {} }}", body.join("; ")).parse()
}

/// The window model on `0 <= i < N and guard`, in one 8 GiB pool `hbm`.
fn window(guard: &str) -> Result<Retention> {
    timed_window(&["W[i] -> [i]", "R[i] -> [i + 1023]"], guard)
}

fn timed_window(clock: &[&str], guard: &str) -> Result<Retention> {
    let g = format!("0 <= i < N and {guard}");
    Layout {
        values: scoped("N", &["V[i]"], &g)?,
        acquires: scoped("N", &["W[i] -> V[i]"], &g)?,
        holds: scoped("N", &["R[i] -> V[i]"], &g)?,
        backing: scoped("N", &["V[i] -> A[i]"], &g)?,
        bytes: scoped("N", &["V[i] -> [8388608]", "A[i] -> [8388608]"], &g)?,
        pools: vec![("hbm".into(), scoped("N", &["A[i]"], &g)?, Some(GIB8))],
    }
    .at(&scoped("N", clock, &g)?)
}

fn at(pairs: &[(&str, i64)]) -> Values {
    pairs.iter().map(|&(name, value)| (name.into(), Int::from(value))).collect()
}

/// Compare `bytes` at each `(cut0, bytes)` with the `fixed` parameters held.
fn assert_cuts(bytes: &PiecewisePolynomial, fixed: &[(&str, i64)], cuts: &[(i64, u128)]) {
    for &(cut, expected) in cuts {
        let mut params = at(fixed);
        params.insert("cut0".into(), cut.into());
        assert_eq!(bytes.evaluate(&params), Ok(Int::from(expected)), "{fixed:?} cut {cut}");
    }
}

#[test]
fn million_stream_peaks_at_eight_gib_without_replay() -> Result<()> {
    let retention = window("N = 1000000")?;
    assert_eq!(retention.depth(), 1);
    let request = Request::default();
    let (usage, peak) = request.run(|| {
        let usage = retention.live(1)?.usage("hbm")?;
        let peak = usage.physical.maximum()?;
        Ok((usage, peak))
    })?;
    assert_eq!(peak, Int::from(GIB8));
    assert_eq!(request.count(Work::MemoryEvent), 0);
    assert!(request.total() < 1_000_000, "{}", request.total());
    // Startup, steady state and drain. The last hold is at 999999 + 1023.
    let cuts = [
        (-1, 0),
        (0, MIB8),
        (511, 512 * MIB8),
        (1023, GIB8),
        (500_000, GIB8),
        (1_000_999, 24 * MIB8),
        (1_001_022, MIB8),
        (1_001_023, 0),
    ];
    let n = [("N", 1_000_000)];
    assert_cuts(&usage.physical, &n, &cuts);
    assert_cuts(&usage.logical, &n, &cuts);
    // The layout reserves every value, so only the live bytes fit the pool.
    let reserved = retention.reserved("hbm")?;
    assert_eq!(reserved.evaluate(&at(&n))?, Int::from(1_000_000 * MIB8));
    Ok(())
}

#[test]
fn scoped_ranges_cover_full_and_short_windows() -> Result<()> {
    let full = window("1024 <= N <= 4096")?.live(1)?.usage("hbm")?;
    assert_eq!(full.physical.maximum()?, Int::from(GIB8));
    assert_cuts(&full.physical, &[("N", 1024)], &[(1023, GIB8), (1024, 1023 * MIB8)]);
    assert_cuts(&full.physical, &[("N", 4096)], &[(2048, GIB8), (5118, MIB8)]);
    let short = window("1 <= N <= 1023")?.live(1)?.usage("hbm")?;
    assert_eq!(short.physical.maximum()?, Int::from(1023 * MIB8));
    let cuts = [(0, MIB8), (9, 10 * MIB8), (1023, 10 * MIB8), (1032, MIB8), (1033, 0)];
    assert_cuts(&short.physical, &[("N", 10)], &cuts);
    Ok(())
}

#[test]
fn live_sets_are_symbolic_in_the_cut() -> Result<()> {
    assert_eq!(Retention::cut_parameters(2), [Name::from("cut0"), Name::from("cut1")]);
    let live = window("N >= 0")?.live(1)?;
    let expected = |name: &str| {
        format!("[N, cut0] -> {{ {name}[i] : 0 <= i < N and cut0 - 1023 <= i <= cut0 }}")
            .parse::<Set>()
    };
    assert!(live.values.is_equal(&expected("V")?)?, "{:?}", live.values);
    assert!(live.allocations.is_equal(&expected("A")?)?, "{:?}", live.allocations);
    Ok(())
}

/// Release precedes allocation within a step. The full clock never holds
/// more than 1023 values, while the one-coordinate prefix ties the release
/// with the next allocation.
#[test]
fn a_shorter_prefix_is_a_conservative_overlap() -> Result<()> {
    let retention =
        timed_window(&["W[i] -> [i, 1]", "R[i] -> [i + 1023, 0]"], "1024 <= N <= 4096")?;
    assert_eq!(retention.depth(), 2);
    for (depth, live) in [(2, 1023), (1, 1024)] {
        let usage = retention.live(depth)?.usage("hbm")?;
        assert_eq!(usage.physical.maximum()?, Int::from(live * MIB8), "{depth}");
    }
    let usage = retention.live(2)?.usage("hbm")?;
    for (step, slot, live) in [(0, 0, 0), (0, 1, 1), (1023, 0, 1023), (1023, 1, 1023)] {
        let params = at(&[("N", 2048), ("cut0", step), ("cut1", slot)]);
        assert_eq!(usage.physical.evaluate(&params)?, Int::from(live * MIB8), "{params:?}");
    }
    Ok(())
}

/// Sizes depend on `S`. Inputs declare `N` and `S` in different orders.
fn parametric(bound: &str) -> Result<Retention> {
    let g = format!("0 <= i < N and 1024 <= N <= 4096 and 0 <= S{bound}");
    Layout {
        values: scoped("N, S", &["V[i]"], &g)?,
        acquires: scoped("S, N", &["W[i] -> V[i]"], &g)?,
        holds: scoped("N, S", &["R[i] -> V[i]"], &g)?,
        backing: scoped("S, N", &["V[i] -> A[i]"], &g)?,
        bytes: scoped("N, S", &["V[i] -> [S]", "A[i] -> [S]"], &g)?,
        pools: vec![("hbm".into(), scoped("S, N", &["A[i]"], &g)?, None)],
    }
    .at(&scoped("S, N", &["W[i] -> [i]", "R[i] -> [i + 1023]"], &g)?)
}

#[test]
fn parametric_sizes_follow_parameter_names() -> Result<()> {
    let retention = parametric(" <= 4096")?;
    let usage = retention.live(1)?.usage("hbm")?;
    assert_eq!(usage.physical.maximum()?, Int::from(4_194_304));
    let fixed = [("S", 7), ("N", 2000)];
    assert_cuts(&usage.physical, &fixed, &[(10, 77), (1500, 7168), (3022, 7), (3023, 0)]);
    assert_eq!(retention.reserved("hbm")?.evaluate(&at(&fixed))?, Int::from(14_000));
    // Without an upper bound on S, no capacity can be proved.
    let open = parametric("")?;
    let peak = open.live(1)?.usage("hbm").and_then(|u| u.physical.maximum());
    assert_eq!(peak, Err(Error::Unbounded));
    Ok(())
}

/// Tiles of 1024 four-byte elements. The final tile holds the remainder.
/// Every tile stays live until `Done[]` at time `N`.
#[test]
fn a_short_final_tile_counts_its_own_bytes() -> Result<()> {
    let g = "i >= 0 and 1024*i < N <= 5000";
    let size = |space: &str| {
        format!(
            "{space}[i] -> [4096] : {g} and 1024*i + 1024 <= N; \
             {space}[i] -> [4*N - 4096*i] : {g} and N < 1024*i + 1024"
        )
    };
    let clock = format!("[N] -> {{ W[i] -> [i] : {g}; Done[] -> [N] : 1 <= N <= 5000 }}");
    let retention = Layout {
        values: scoped("N", &["V[i]"], g)?,
        acquires: scoped("N", &["W[i] -> V[i]"], g)?,
        holds: scoped("N", &["Done[] -> V[i]"], g)?,
        backing: scoped("N", &["V[i] -> T[i]"], g)?,
        bytes: format!("[N] -> {{ {}; {} }}", size("V"), size("T")).parse()?,
        pools: vec![("tiles".into(), scoped("N", &["T[i]"], g)?, None)],
    }
    .at(&clock.parse()?)?;
    let usage = retention.live(1)?.usage("tiles")?;
    assert_eq!(usage.physical.maximum()?, Int::from(20_000));
    // N = 2500 gives two full tiles and one of 1808 bytes.
    let cuts = [(-1, 0), (0, 4096), (1, 8192), (2, 10_000), (2500, 10_000), (2501, 0)];
    assert_cuts(&usage.physical, &[("N", 2500)], &cuts);
    assert_cuts(&usage.physical, &[("N", 2048)], &[(1, 8192), (2048, 8192)]);
    let reserved = retention.reserved("tiles")?;
    assert_eq!(reserved.evaluate(&at(&[("N", 2500)]))?, Int::from(10_000));
    assert_eq!(reserved.maximum()?, Int::from(20_000));
    Ok(())
}

/// Each forward layer defines two outputs in separate pools. Backward
/// layers run in reverse and hold both.
fn layers() -> Result<Retention> {
    let g = "0 <= l < L <= 64";
    let pool = |name: &str| scoped::<Set>("L", &[name], g);
    Layout {
        values: scoped("L", &["Act[l]", "Stats[l]"], g)?,
        acquires: scoped("L", &["Fwd[l] -> Act[l]", "Fwd[l] -> Stats[l]"], g)?,
        holds: scoped("L", &["Bwd[l] -> Act[l]", "Bwd[l] -> Stats[l]"], g)?,
        backing: scoped("L", &["Act[l] -> ActBuf[l]", "Stats[l] -> StatBuf[l]"], g)?,
        bytes: scoped(
            "L",
            &["Act[l] -> [100]", "ActBuf[l] -> [100]", "Stats[l] -> [1]", "StatBuf[l] -> [1]"],
            g,
        )?,
        pools: vec![
            ("stats".into(), pool("StatBuf[l]")?, None),
            ("act".into(), pool("ActBuf[l]")?, None),
        ],
    }
    .at(&scoped("L", &["Fwd[l] -> [l]", "Bwd[l] -> [2*L - 1 - l]"], g)?)
}

#[test]
fn multiple_outputs_are_counted_per_pool() -> Result<()> {
    let retention = layers()?;
    for (pool, size) in [("stats", 1), ("act", 100)] {
        let usage = retention.live(1)?.usage(pool)?;
        assert_eq!(usage.physical.maximum()?, Int::from(64 * size), "{pool}");
        // With L = 4, layer l is live from l through 7 - l.
        let cuts = [(-1, 0), (3, 4 * size), (4, 4 * size), (5, 3 * size), (7, size), (8, 0)];
        assert_cuts(&usage.physical, &[("L", 4)], &cuts);
        let reserved = retention.reserved(pool)?;
        assert_eq!(reserved.evaluate(&at(&[("L", 4)]))?, Int::from(4 * size), "{pool}");
    }
    Ok(())
}

#[test]
fn odd_holes_halve_the_window() -> Result<()> {
    let retention = window("i % 2 = 0 and N = 1000000")?;
    let usage = retention.live(1)?.usage("hbm")?;
    assert_eq!(usage.physical.maximum()?, Int::from(512 * MIB8));
    let cuts = [(0, MIB8), (1, MIB8), (1023, 512 * MIB8), (1024, 512 * MIB8)];
    let n = [("N", 1_000_000)];
    assert_cuts(&usage.physical, &n, &cuts);
    assert_cuts(&usage.physical, &n, &[(1_001_021, MIB8), (1_001_022, 0)]);
    let reserved = retention.reserved("hbm")?;
    assert_eq!(reserved.evaluate(&at(&n))?, Int::from(500_000 * MIB8));
    Ok(())
}

/// Two views share one 64-byte block. `ViewA` lives at `3i` and `3i + 1`,
/// `ViewB` at `3i + 1` and `3i + 2`, and the block at all three.
fn views() -> Result<Retention> {
    let g = "0 <= i < N <= 1000000";
    Layout {
        values: scoped("N", &["ViewA[i]", "ViewB[i]"], g)?,
        acquires: scoped("N", &["W[i] -> ViewA[i]", "Slice[i] -> ViewB[i]"], g)?,
        holds: scoped("N", &["Slice[i] -> ViewA[i]", "R[i] -> ViewB[i]"], g)?,
        backing: scoped("N", &["ViewA[i] -> Block[i]", "ViewB[i] -> Block[i]"], g)?,
        bytes: scoped("N", &["ViewA[i] -> [64]", "ViewB[i] -> [32]", "Block[i] -> [64]"], g)?,
        pools: vec![("blocks".into(), scoped("N", &["Block[i]"], g)?, None)],
    }
    .at(&scoped("N", &["W[i] -> [3i]", "Slice[i] -> [3i + 1]", "R[i] -> [3i + 2]"], g)?)
}

#[test]
fn views_count_logically_but_share_physical_blocks() -> Result<()> {
    let retention = views()?;
    let usage = retention.live(1)?.usage("blocks")?;
    // Coupled floors must not stall the maximum: both calls share one work budget.
    let request = Request::new(Some(20_000), None);
    let (logical, physical) =
        request.run(|| Ok((usage.logical.maximum()?, usage.physical.maximum()?)))?;
    assert_eq!(logical, Int::from(96));
    assert_eq!(physical, Int::from(64));
    let n = [("N", 10)];
    assert_cuts(&usage.logical, &n, &[(0, 64), (1, 96), (2, 32), (29, 32), (30, 0)]);
    assert_cuts(&usage.physical, &n, &[(0, 64), (1, 64), (2, 64), (29, 64), (30, 0)]);
    assert_eq!(retention.reserved("blocks")?.evaluate(&at(&n))?, Int::from(640));
    let live = retention.live(1)?;
    let values = "[N, cut0] -> { ViewA[i] : 0 <= i < N <= 1000000 and 3i <= cut0 <= 3i + 1; \
                  ViewB[i] : 0 <= i < N <= 1000000 and 3i + 1 <= cut0 <= 3i + 2 }";
    assert!(live.values.is_equal(&values.parse()?)?, "{:?}", live.values);
    let blocks = "[N, cut0] -> { Block[i] : 0 <= i < N <= 1000000 and 3i <= cut0 <= 3i + 2 }";
    assert!(live.allocations.is_equal(&blocks.parse()?)?, "{:?}", live.allocations);
    Ok(())
}

#[test]
fn strided_views_attain_the_physical_peak_and_fit_exactly() -> Result<()> {
    let trace = views()?;
    let context = "[N]->{[]:0<=N<=1000000}".parse()?;
    let mut profile = trace.profile(&context, 1)?;
    Request::new(Some(20_000), None).run(|| {
        let peak = profile.peak("blocks")?.unwrap();
        assert_eq!(peak.bytes, Int::from(64));
        assert_eq!(peak.allocations.count(&Values::new())?, Int::from(1));
        profile.set_capacity("blocks", Some(63))?;
        assert!(profile.fitting()?.is_equal(&"[N]->{[]:N=0}".parse()?)?);
        profile.set_capacity("blocks", Some(64))?;
        assert!(profile.fitting()?.is_equal(&context)?);
        Ok(())
    })
}

/// Replay sweeps every event of a short stream and agrees with the formula.
#[test]
fn finite_replay_agrees_on_short_streams() -> Result<()> {
    let retention = window("N >= 0")?;
    for (n, cut, live) in [(10, 9, 10), (2048, 1023, 1024)] {
        let request = Request::default();
        let check = request.run(|| retention.check(&at(&[("N", n)]), 1, 1 << 14))?;
        let RetentionCheck::Fits(peaks) = check else { panic!("{check:?}") };
        let [peak] = &peaks[..] else { panic!("{peaks:?}") };
        let bytes = live * MIB8;
        assert_eq!(
            (peak.pool, peak.cut.clone(), peak.logical, peak.physical),
            (Name::from("hbm"), Some(Cut::Time(vec![Int::from(cut)])), bytes, bytes)
        );
        assert!(request.count(Work::MemoryEvent) >= usize::try_from(2 * n).unwrap());
    }
    Ok(())
}

#[test]
fn budgets_limits_and_cancellation_never_mean_fits() -> Result<()> {
    let retention = window("1024 <= N <= 4096")?;
    let query = || retention.live(1)?.usage("hbm")?.physical.maximum();
    let full = Request::default();
    assert_eq!(full.run(query)?, Int::from(GIB8));
    for limit in [1, full.total() / 2] {
        let short = Request::new(Some(limit), None).run(query);
        assert_eq!(short, Err(Error::Limit(Limit::Work)), "{limit}");
    }
    let stopped = Request::default();
    stopped.cancel();
    assert_eq!(stopped.run(query), Err(Error::Cancelled));
    let replay = Request::default();
    replay.cancel();
    let check = replay.run(|| retention.check(&at(&[("N", 2048)]), 1, 1 << 14));
    assert!(matches!(check, Err(Error::Cancelled)), "{check:?}");
    Ok(())
}

#[test]
fn a_nested_clock_gives_the_peak_of_its_flat_form() -> Result<()> {
    let flat = timed_window(&["W[i] -> [i, 0]", "R[i] -> [i + 1023, 1]"], "true")?;
    let nested = timed_window(&["W[i] -> [[i] -> [0]]", "R[i] -> [[i + 1023] -> [1]]"], "true")?;
    let context = "[N] -> { [] : N = 2000 }".parse()?;
    let peak = |retention: &Retention| {
        let profile = retention.profile(&context, 2)?;
        Ok::<_, Error>(profile.peak("hbm")?.map(|peak| peak.bytes))
    };
    assert_eq!(peak(&nested)?, peak(&flat)?);
    Ok(())
}
