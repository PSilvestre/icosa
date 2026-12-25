//! Compare a symbolic peak-memory proof with finite replay as a stream grows.
//!
//! Writer `W[i]` acquires an 8 MiB value at time `i` and reader `R[i]` holds
//! it at time `i + 1023`, so at most 1024 values are live. The symbolic query
//! derives the peak from the formulas and replays no events. Replay sweeps
//! every event at one size and stops at `REPLAY_MAX`. Both peaks must equal
//! `min(n, 1024) * 8 MiB`. The output is tab-separated.
use icosa::{Error, Int, Request, Result, Values, runtime::Work};
use icosa_planning::retention::{Pool, Retention, RetentionCheck, Storage};

const REPLAY_MAX: u64 = 1 << 16;
const VALUE_BYTES: u64 = 8_388_608;

/// The stream with exactly `n` writers in one unbounded pool.
fn stream(n: u64) -> Result<Retention> {
    let scoped = |pieces: &[&str]| {
        let body: Vec<_> = pieces.iter().map(|p| format!("{p} : 0 <= i < N and N = {n}")).collect();
        format!("[N] -> {{ {} }}", body.join("; "))
    };
    let clock = scoped(&["W[i] -> [i]", "R[i] -> [i + 1023]"]).parse()?;
    let allocations = scoped(&["A[i]"]).parse()?;
    let storage = Storage {
        values: scoped(&["V[i]"]).parse()?,
        acquires: scoped(&["W[i] -> V[i]"]).parse()?,
        holds: scoped(&["R[i] -> V[i]"]).parse()?,
        backing: scoped(&["V[i] -> A[i]"]).parse()?,
        bytes: scoped(&["V[i] -> [8388608]", "A[i] -> [8388608]"]).parse()?,
        pools: vec![Pool { name: "hbm".into(), allocations, capacity: None }],
    };
    storage.prepare()?.at(&clock)
}

/// The result, work units and memory events of one query.
fn measure<T>(query: impl FnOnce() -> Result<T>) -> Result<(T, usize, usize)> {
    let request = Request::default();
    let value = request.run(query)?;
    Ok((value, request.total(), request.count(Work::Caller)))
}

fn replay(retention: &Retention, n: u64, expected: u64) -> Result<String> {
    if n > REPLAY_MAX {
        return Ok("-\t-\t-".into());
    }
    let params = Values::from([("N".into(), Int::from(n))]);
    let limit =
        usize::try_from(4 * n).map_err(|_| Error::Invalid("replay size exceeds usize".into()))?;
    let (check, work, events) = measure(|| retention.check(&params, 1, limit))?;
    let RetentionCheck::Fits(peaks) = check else {
        return Err(Error::Invalid(format!("an unbounded pool must fit: {check:?}")));
    };
    let peak = peaks.first().map_or(0, |peak| peak.physical);
    assert_eq!(peak, u128::from(expected), "replay peak at n = {n}");
    Ok(format!("{peak}\t{work}\t{events}"))
}

fn main() -> Result<()> {
    println!("n\tsymbolic_peak\tsymbolic_work\treplay_peak\treplay_work\treplay_events");
    for n in [32, 1 << 10, 1 << 12, 1 << 14, 1 << 16, 1_000_000] {
        let expected = n.min(1024) * VALUE_BYTES;
        let retention = stream(n)?;
        let (peak, work, events) = measure(|| retention.live(1)?.usage("hbm")?.physical.maximum())?;
        assert_eq!(events, 0, "a symbolic query replays no events");
        assert_eq!(peak, Int::from(expected), "symbolic peak at n = {n}");
        println!("{n}\t{peak}\t{work}\t{}", replay(&retention, n, expected)?);
    }
    Ok(())
}

#[test]
fn symbolic_peaks_match_a_replay() -> Result<()> {
    main()
}
