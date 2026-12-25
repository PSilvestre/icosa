//! Enumerate every legal priority order of a two-batch, four-stage pipeline.
//! The oracle steps one unit of time at a time and counts live bytes at each cut.
use super::PIPELINE;
use crate::lifetimes::layout::Layout;
use crate::nm;
use icosa::schedule::retention::PreparedStorage;
use icosa::schedule::timeline::{Resources, Task};
use icosa::{Point, Result, Values};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};

const EVENTS: [&str; 8] =
    ["PrepareA", "SendA", "WaitA", "FinishA", "PrepareB", "SendB", "WaitB", "FinishB"];
const UNITS: [&str; 3] = ["gpu", "link", "host"];
const PORT: [usize; 8] = [0, 1, 2, 0, 0, 1, 2, 0];
const LENGTH: [u64; 8] = [2, 4, 1, 1, 2, 2, 1, 4];

type Order = [usize; 8];

fn orders() -> impl Iterator<Item = Order> {
    // Choose the positions of batch B. Each batch has a fixed internal order.
    (0u8..=u8::MAX).filter(|mask| mask.count_ones() == 4).map(|mask| {
        let mut next = [0, 4];
        std::array::from_fn(|i| {
            let batch = usize::from((mask >> i) & 1);
            let event = next[batch];
            next[batch] += 1;
            event
        })
    })
}

fn layout() -> Result<PreparedStorage> {
    let data: Value = serde_json::from_str(PIPELINE).unwrap();
    let spec = &data["layout"]["pools"];
    let text = |key: &str| spec[key].as_str().unwrap();
    let allocations = spec["pools"][0]["allocations"].as_str().unwrap();
    Layout {
        values: text("values").parse()?,
        acquires: text("acquires").parse()?,
        holds: text("holds").parse()?,
        backing: text("backing").parse()?,
        bytes: text("bytes").parse()?,
        pools: vec![(nm("hbm"), allocations.parse()?, None)],
    }
    .prepare()
}

fn hardware(lanes: [u64; 3]) -> Resources {
    let tasks = EVENTS.iter().enumerate().map(|(i, event)| {
        let demands = BTreeMap::from([(nm(UNITS[PORT[i]]), 1)]);
        (nm(event), Task { duration: LENGTH[i], demands })
    });
    Resources {
        capacities: UNITS.map(nm).into_iter().zip(lanes).collect(),
        tasks: tasks.collect(),
        ..Resources::default()
    }
}

#[derive(Default)]
struct Trace {
    start: [u128; 8],
    end: [u128; 8],
    idle: [u128; 3],
}

fn dispatch(trace: &mut Trace, order: Order, t: u128, mut free: [u64; 3]) -> [u64; 3] {
    for (i, &end) in trace.end.iter().enumerate() {
        if end > t {
            free[PORT[i]] -= 1;
        }
    }
    for i in order {
        let ready = i.is_multiple_of(4) || (1..=t).contains(&trace.end[i - 1]);
        if trace.end[i] == 0 && ready && free[PORT[i]] != 0 {
            trace.start[i] = t;
            trace.end[i] = t + u128::from(LENGTH[i]);
            free[PORT[i]] -= 1;
        }
    }
    free
}

fn simulate(order: Order, lanes: [u64; 3]) -> Trace {
    let mut trace = Trace::default();
    for t in 0..LENGTH.into_iter().sum::<u64>() {
        let t = u128::from(t);
        if trace.end.iter().all(|&end| (1..=t).contains(&end)) {
            break;
        }
        let free = dispatch(&mut trace, order, t, lanes);
        for (total, slots) in trace.idle.iter_mut().zip(free) {
            *total += u128::from(slots);
        }
    }
    trace
}

fn bytes(trace: &Trace, t: u128, inclusive: bool) -> u128 {
    // A and its alias have one backing block held through WaitA. B's
    // scratch starts at FinishB, which can coincide with the end of WaitB.
    [(0, 2, 8), (4, 6, 1), (7, 7, 6)]
        .into_iter()
        .filter(|&(first, last, _)| {
            trace.start[first] <= t && (t < trace.end[last] || inclusive && t == trace.end[last])
        })
        .map(|(_, _, size)| size)
        .sum()
}

fn check(
    order: Order,
    lanes: [u64; 3],
    resources: &Resources,
    storage: &PreparedStorage,
) -> Result<(u128, u128, u128)> {
    let points = order.map(|i| Point::new(EVENTS[i], Vec::<i32>::new()));
    let position = |id| order.iter().position(|&i| i == id).unwrap();
    let edges = [0, 1, 2, 4, 5, 6].map(|i| (position(i), position(i + 1)));
    let actual = resources.run(&points, &edges, Some((storage, &Values::new(), 64)))?;
    let trace = simulate(order, lanes);
    let duration = *trace.end.iter().max().unwrap();
    assert_eq!(actual.starts, order.map(|i| trace.start[i]), "{order:?}");
    assert_eq!(actual.ends, order.map(|i| trace.end[i]), "{order:?}");
    assert_eq!(actual.makespan, duration);
    assert_eq!(UNITS.map(|port| actual.idle[&nm(port)]), trace.idle);
    let peak = (0..=duration).map(|t| bytes(&trace, t, true)).max().unwrap();
    let area = (0..duration).map(|t| bytes(&trace, t, false)).sum::<u128>();
    assert_eq!(actual.peaks[&nm("hbm")], peak);
    assert_eq!(actual.memory_time, area);
    Ok((duration, peak, area))
}

#[test]
fn all_pipeline_orders_match_discrete_time_and_physical_storage() -> Result<()> {
    let storage = layout()?;
    for lanes in [[1, 1, 1], [2, 1, 1], [2, 2, 1]] {
        let resources = hardware(lanes);
        let results = orders()
            .map(|order| check(order, lanes, &resources, &storage))
            .collect::<Result<Vec<_>>>()?;
        assert_eq!(results.len(), 70);
        if lanes == [1, 1, 1] {
            let outcomes = results.into_iter().collect::<BTreeSet<_>>();
            assert_eq!(outcomes, BTreeSet::from([(10, 15, 85), (13, 9, 87)]));
        }
    }
    Ok(())
}
