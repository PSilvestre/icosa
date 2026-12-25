use crate::lifetimes::layout::Layout;
use crate::{controlled, nm};
use icosa::{Error, Int, Point, Problem, Request, Result, Values, schedule::SharedOptions};
use icosa_planning::objectives::{Candidate, Cost, Machine, Metric, Objectives, Source, Tier};
use icosa_planning::retention::{Cut, RetentionCheck};
use icosa_planning::timeline::{Idle, Resources, Task, Timeline};

fn point(name: &str) -> Point {
    Point::new(name, [0])
}

fn task(duration: u64, demands: &[(&str, u64)]) -> Task {
    Task { duration, demands: demands.iter().map(|&(name, n)| (nm(name), n)).collect() }
}

#[test]
fn blocked_task_does_not_reserve_an_idle_link() -> Result<()> {
    let order = ["Compute", "Join", "Transfer", "Tail", "Done"].map(point);
    let model = Resources {
        capacities: [(nm("gpu"), 1), (nm("link"), 1)].into(),
        tasks: [
            (nm("Compute"), task(4, &[("gpu", 1)])),
            (nm("Join"), task(2, &[("gpu", 1), ("link", 1)])),
            (nm("Transfer"), task(3, &[("link", 1)])),
            (nm("Tail"), task(10, &[("link", 1)])),
            (nm("Done"), task(0, &[])),
        ]
        .into(),
        overrides: [(point("Tail"), task(1, &[("gpu", 1)]))].into(),
    };
    let run = || model.run(&order, &[(1, 3), (2, 4), (3, 4)], None);
    let (result, full) = controlled(run)?;
    check_overlap(&result);
    assert!(full.total() > 0);
    assert_eq!(Request::new(Some(full.total()), None).run(run)?, result);
    Ok(())
}

#[test]
fn zero_duration_barrier_unlocks_a_wide_request_at_the_same_tick() -> Result<()> {
    let model = Resources {
        capacities: [(nm("gpu"), 4)].into(),
        tasks: [
            (nm("Warmup"), task(2, &[("gpu", 2)])),
            (nm("Barrier"), task(0, &[("gpu", 4)])),
            (nm("Wide"), task(1, &[("gpu", 3)])),
            (nm("Other"), task(2, &[("gpu", 2)])),
        ]
        .into(),
        ..Resources::default()
    };
    let order = ["Warmup", "Barrier", "Wide", "Other"].map(point);
    let timeline = model.run(&order, &[(0, 1), (1, 2), (0, 3)], None)?;
    assert_eq!(timeline.starts, [0, 2, 2, 3]);
    assert_eq!(timeline.critical_path, [0, 1, 2, 3]);
    assert_eq!(timeline.idle[&nm("gpu")], 2 * 2 + 1 + 2 * 2);
    Ok(())
}

#[test]
fn last_completing_hold_keeps_aliases_through_tied_workspace_start() -> Result<()> {
    let storage = Layout {
        values: "{ V[0]; V[1]; Temp[0] }".parse()?,
        acquires: "{ A[0] -> V[0]; B[0] -> V[1]; C[0] -> Temp[0] }".parse()?,
        holds: "{ Wait[0] -> V[0]; Read[0] -> V[0]; B[0] -> V[1] }".parse()?,
        backing: "{ V[i] -> Block[0] : 0 <= i <= 1; Temp[0] -> Scratch[0] }".parse()?,
        bytes: "{ V[i] -> [4] : 0 <= i <= 1; Temp[0] -> [3]; Block[0] -> [8]; Scratch[0] -> [3] }"
            .parse()?,
        pools: vec![(nm("hbm"), "{ Block[0]; Scratch[0] }".parse()?, Some(10))],
    }
    .prepare()?;
    let names = ["A", "B", "Wait", "Read", "C"];
    let model = Resources {
        tasks: names.map(nm).into_iter().zip([2, 4, 5, 1, 3].map(|d| task(d, &[]))).collect(),
        ..Resources::default()
    };
    let order = names.map(point);
    let edges = [(0, 2), (0, 3), (1, 3), (2, 4)];
    let binding = Values::new();
    let layout = Some((&storage, &binding, 64));
    let timeline = model.run(&order, &edges, layout)?;
    assert_eq!(timeline.starts, [0, 0, 2, 4, 7]);
    assert_eq!(timeline.ends, [2, 4, 7, 5, 10]);
    assert_eq!(timeline.memory_time, 8 * 7 + 3 * 3);
    assert_eq!(timeline.peaks[&nm("hbm")], 11);
    assert_eq!(timeline.peak_times[&nm("hbm")], 7);
    assert!(matches!(model.run(&order, &edges[1..], layout), Err(Error::Invalid(_))));
    assert!(matches!(model.run(&order[..4], &edges[..3], layout), Err(Error::Invalid(_))));
    Ok(())
}

// `V[0]` is released before `V[1]` starts in serial order. Elapsed intervals
// touch at tick 2, and a one-coordinate cut merges the release and the acquire.
#[test]
fn serial_timed_and_prefix_peaks_differ_for_one_order() -> Result<()> {
    let storage = Layout {
        values: "{ V[i] : 0 <= i <= 1 }".parse()?,
        acquires: "{ A[0] -> V[0]; B[0] -> V[1] }".parse()?,
        holds: "{ Ra[0] -> V[0]; Rb[0] -> V[1] }".parse()?,
        backing: "{ V[i] -> M[i] : 0 <= i <= 1 }".parse()?,
        bytes: "{ V[i] -> [4] : 0 <= i <= 1; M[i] -> [4] : 0 <= i <= 1 }".parse()?,
        pools: vec![(nm("hbm"), "{ M[i] : 0 <= i <= 1 }".parse()?, None)],
    };
    let problem: Problem = "domain={A[0];Ra[0];B[0];Rb[0]}
        order={A[0]->Ra[0];Ra[0]->B[0];B[0]->Rb[0]}"
        .parse()?;
    let model = Objectives {
        context: "{[]}".parse()?,
        machine: Machine::Serial { limit: 64, costs: [].into(), slots: None },
        storage: Some(storage.prepare()?),
        tiers: vec![Tier::Worst(Cost::Metric(Metric::Peak("hbm".into())))],
    };
    let family = Source::Family(SharedOptions::default());
    let ranking = model.rank(&problem, &[Candidate { name: "all".into(), source: family }])?;
    let peak = &ranking.best().unwrap().serial.as_ref().unwrap().peaks[0];
    assert_eq!((peak.physical, &peak.cut), (4, &Some(Cut::Ordinal(0))));

    let layout = storage.prepare()?;
    let names = ["A", "Ra", "B", "Rb"];
    let lane = Resources {
        capacities: [(nm("gpu"), 1)].into(),
        tasks: names.map(|name| (nm(name), task(1, &[("gpu", 1)]))).into(),
        ..Resources::default()
    };
    let params = Values::new();
    let edges = [(0, 1), (1, 2), (2, 3)];
    let timed = lane.run(&names.map(point), &edges, Some((&layout, &params, 64)))?;
    assert_eq!((timed.peaks[&nm("hbm")], timed.peak_times[&nm("hbm")]), (8, 2));

    let clock = "{ A[0] -> [0,0]; Ra[0] -> [1,0]; B[0] -> [1,1]; Rb[0] -> [2,0] }".parse()?;
    let retention = layout.at(&clock)?;
    for (depth, physical, cut) in [(2, 4, vec![0, 0]), (1, 8, vec![1])] {
        let check = retention.check(&params, depth, 64)?;
        let RetentionCheck::Fits(peaks) = check else { panic!("the pool is unlimited") };
        let cut: Vec<_> = cut.into_iter().map(Int::from).collect();
        assert_eq!((peaks[0].physical, &peaks[0].cut), (physical, &Some(Cut::Time(cut))));
    }
    Ok(())
}

#[test]
fn validation_and_checked_idle_totals() -> Result<()> {
    let mut model = Resources::default();
    assert_eq!(model.run(&[], &[], None)?, Timeline::default());
    let order = [Point::new("A", [0]), Point::new("A", [1])];
    assert!(matches!(model.run(&order, &[], None), Err(Error::Invalid(_))));
    model.capacities.insert(nm("gpu"), 1);
    for bad in [("gpu", 0), ("gpu", 2), ("unknown", 1)] {
        model.tasks.insert(nm("A"), task(1, &[bad]));
        assert!(matches!(model.run(&order, &[], None), Err(Error::Invalid(_))));
    }
    Ok(())
}
#[test]
fn invalid_edges_and_overflow() -> Result<()> {
    let order = [Point::new("A", [0]), Point::new("A", [1])];
    let mut model = Resources::default();
    model.capacities.insert(nm("gpu"), 1);
    model.tasks.insert(nm("A"), task(u64::MAX, &[("gpu", 1)]));
    for bad in [(0, 0), (1, 0), (1, 2)] {
        assert!(matches!(model.run(&order, &[bad], None), Err(Error::Invalid(_))));
    }
    let duplicate = [point("A"), point("A")];
    assert!(matches!(model.run(&duplicate, &[], None), Err(Error::Invalid(_))));
    assert_eq!(model.run(&order, &[], None)?.makespan, 2 * u128::from(u64::MAX));
    model.capacities.insert(nm("link"), u64::MAX);
    assert!(matches!(model.run(&order, &[], None), Err(Error::Invalid(_))));
    Ok(())
}

fn check_overlap(result: &Timeline) {
    assert_eq!(result.starts, [0, 4, 0, 6, 7]);
    assert_eq!(result.ends, [4, 6, 3, 7, 7]);
    assert_eq!(result.makespan, 7);
    assert_eq!(result.critical_path, [0, 1, 3]);
    assert_eq!(result.idle[&nm("gpu")], 0);
    assert_eq!(result.idle[&nm("link")], 2);
    assert_eq!(
        result.idle_intervals[&nm("link")],
        [Idle { start: 3, end: 4, free: 1 }, Idle { start: 6, end: 7, free: 1 },]
    );
}
