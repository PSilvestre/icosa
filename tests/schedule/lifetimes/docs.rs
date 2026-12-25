//! The two-coordinate example in `docs/retention.md`, kept in sync by hand.
use icosa::schedule::retention::{Pool, RetentionCheck, Storage};
use icosa::{Int, Relation, Result, Set, Values};

#[test]
fn documented_two_coordinate_example() -> Result<()> {
    let clock: Relation = "{ P[i] -> [i, 0]; R[i] -> [i + 1, 1] }".parse()?;
    let values: Set = "[N] -> { A[i] : 0 <= i < N <= 64 }".parse()?;
    let acquires: Relation = "[N] -> { P[i] -> A[i] : 0 <= i < N <= 64 }".parse()?;
    let holds: Relation = "[N] -> { R[i] -> A[i] : 0 <= i < N <= 64 }".parse()?;
    let backing: Relation = "[N] -> { A[i] -> Buf[i] : 0 <= i < N <= 64 }".parse()?;
    let bytes: Relation = "{ A[i] -> [64]; Buf[i] -> [64] }".parse()?;
    let buffers: Set = "[N] -> { Buf[i] : 0 <= i < N <= 64 }".parse()?;
    let pools = vec![Pool { name: "device".into(), allocations: buffers, capacity: Some(128) }];
    let storage = Storage { values, acquires, holds, backing, bytes, pools };
    let retention = storage.prepare()?.at(&clock)?;

    let live = retention.live(2)?;
    let usage = retention.usage("device", 2)?;
    let at = Values::from([
        ("N".into(), Int::from(4)),
        ("cut0".into(), Int::from(2)),
        ("cut1".into(), Int::from(0)),
    ]);
    assert_eq!(live.allocations.count(&at)?, Int::from(2));
    assert_eq!(usage.physical.evaluate(&at)?, Int::from(128));
    assert_eq!(usage.physical.maximum()?, Int::from(128));
    assert_eq!(retention.reserved("device")?.evaluate(&at)?, Int::from(256));

    let context = "[N] -> { [] : 1 <= N <= 64 }".parse()?;
    let mut profile = retention.profile(&context, 2)?;
    let peak = profile.peak("device")?.unwrap();
    assert_eq!(peak.bytes, Int::from(128));
    assert!(profile.fitting()?.is_equal(&context)?);
    profile.set_capacity("device", Some(64))?;
    assert!(profile.fitting()?.is_equal(&"[N] -> { [] : N = 1 }".parse()?)?);

    let params = Values::from([("N".into(), Int::from(4))]);
    let RetentionCheck::Fits(peaks) = retention.check(&params, 2, 1_000)? else { unreachable!() };
    assert_eq!(peaks[0].physical, 128);
    assert_eq!(peaks[0].cut, [1, 0].map(Int::from));
    Ok(())
}
