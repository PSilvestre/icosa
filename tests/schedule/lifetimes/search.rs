//! Storage-aware clock search through `Objectives::best`.
//!
//! Every result is replayed independently: the clock is rechecked against the
//! original rules, instantiated per binding, and its serial order is swept with
//! the storage relations. Storage sweeps sequence events by serial ordinal,
//! even within one outer tick.
use crate::nm;
use icosa::schedule::objectives::{Layout, Machine, Measured, Objectives};
use icosa::schedule::retention::{Pool, Retained, Storage, Violation};
use icosa::schedule::{Plan, Step};
use icosa::{
    Error, Goals, Int, Point, Problem, Relation, Request, Result, Schedule, Set, SharedOptions,
    Values, Work,
};
use std::collections::BTreeMap;

const LIMIT: usize = 64;

const SCALAR: &str = "domain={A[];B[];C[];D[];E[]}
    use_a={A[]->C[];A[]->E[]}
    use_b={B[]->D[]}
    near={C[]~D[]}";

const GATHER: &str = "domain=[N]->{P[i]:0<=i<N;F[]}
    all={P[i]->F[]}";

const LATE: &str = "domain=[N]->{P[i]:0<=i<N;R[i]:0<=i<N}
    read={P[i]->R[i]}
    late={P[1]->R[0]}";

/// Owned storage relations, one pool, the search context and its bindings.
struct Case {
    values: Set,
    acquires: Relation,
    holds: Relation,
    backing: Relation,
    bytes: Relation,
    allocations: Set,
    context: Set,
    bindings: Vec<Values>,
    costs: &'static [(&'static str, u64)],
}

/// Serial index, start and end in cost units of each event.
type Slots = BTreeMap<Point, (usize, u128, u128)>;
/// A serial position and its work offset.
type Mark = (usize, u128);

struct Occupancy {
    memory_time: u128,
    live: Vec<u128>,
}

impl Occupancy {
    fn peak(&self) -> u128 {
        self.live.iter().copied().max().unwrap_or(0)
    }
}

/// `Va` lives from `A` to `C` and `E`, `Vb` from `B` to `D`, and `Vd` is
/// scratch of `D`. Each value has its own allocation of equal size.
fn scalar_case() -> Result<Case> {
    Ok(Case {
        values: "{Va[];Vb[];Vd[]}".parse()?,
        acquires: "{A[]->Va[];B[]->Vb[];D[]->Vd[]}".parse()?,
        holds: "{C[]->Va[];E[]->Va[];D[]->Vb[]}".parse()?,
        backing: "{Va[]->Ma[];Vb[]->Mb[];Vd[]->Md[]}".parse()?,
        bytes: "{Va[]->[8];Ma[]->[8];Vb[]->[2];Mb[]->[2];Vd[]->[4];Md[]->[4]}".parse()?,
        allocations: "{Ma[];Mb[];Md[]}".parse()?,
        context: "{[]}".parse()?,
        bindings: vec![Values::new()],
        costs: &[("C", 3)],
    })
}

/// `P[i]` defines an 8-byte block `V[i]` in `M[i]`, released by `holds`.
fn stream(holds: &str) -> Result<Case> {
    Ok(Case {
        values: "[N]->{V[i]:0<=i<N}".parse()?,
        acquires: "[N]->{P[i]->V[i]:0<=i<N}".parse()?,
        holds: holds.parse()?,
        backing: "[N]->{V[i]->M[i]:0<=i<N}".parse()?,
        bytes: "[N]->{V[i]->[8]:0<=i<N;M[i]->[8]:0<=i<N}".parse()?,
        allocations: "[N]->{M[i]:0<=i<N}".parse()?,
        context: "[N]->{[]:1<=N<=3}".parse()?,
        bindings: (1..=3).map(|n| Values::from([(nm("N"), Int::from(n))])).collect(),
        costs: &[],
    })
}

impl Case {
    fn solve(
        &self,
        memory_time: Option<(u32, u32)>,
        problem: &Problem,
        strategy: &SharedOptions,
        capacity: Option<u128>,
        limit: usize,
    ) -> Result<Measured> {
        let pools =
            vec![Pool { name: "hbm".into(), allocations: self.allocations.clone(), capacity }];
        let storage = Storage {
            values: self.values.clone(),
            acquires: self.acquires.clone(),
            holds: self.holds.clone(),
            backing: self.backing.clone(),
            bytes: self.bytes.clone(),
            pools,
        };
        let costs = self.costs.iter().map(|&(name, units)| (name.into(), units)).collect();
        Objectives {
            context: self.context.clone(),
            limit,
            costs,
            tiers: vec![],
            machine: Machine::Serial,
            layout: Layout::Pools(storage.prepare()?),
        }
        .best(problem, strategy, memory_time)
    }

    fn replay(&self, problem: &Problem, found: &Measured, params: &Values) -> Result<Occupancy> {
        let order = serial(problem, &found.schedule, params)?;
        occupancy(self, &slots(&order, self.costs), params)
    }

    /// Memory-time and the peak are the worst over all bindings. The cut is
    /// the earliest serial ordinal of the peak at its binding. Every case
    /// backs one value per allocation, so logical and physical bytes agree.
    fn assert_measured(&self, problem: &Problem, found: &Measured) -> Result<()> {
        assert!(found.summary.slots.is_none());
        let mut worst = (0, 0);
        for params in &self.bindings {
            let replay = self.replay(problem, found, params)?;
            worst = (worst.0.max(replay.memory_time), worst.1.max(replay.peak()));
        }
        let [peak] = found.summary.peaks.as_slice() else { panic!("expected one pool") };
        assert_eq!(
            (found.summary.memory_time, peak.physical, peak.logical),
            (worst.0, worst.1, worst.1)
        );
        let live = self.replay(problem, found, &peak.parameters)?.live;
        let first = live.iter().position(|&bytes| bytes == peak.physical).map(Int::from);
        assert_eq!(peak.pool, nm("hbm"));
        assert_eq!(peak.cut, first.into_iter().collect::<Vec<_>>());
        Ok(())
    }
}

/// Recheck the clock against the original rules and return its serial order.
fn serial(problem: &Problem, schedule: &Schedule, params: &Values) -> Result<Vec<Point>> {
    problem.check_clock(schedule.clock().unwrap())?;
    let checked = schedule.instantiate(params, LIMIT)?;
    Ok(checked.plan().0.iter().flat_map(|step| step.points().iter().cloned()).collect())
}

fn slots(order: &[Point], costs: &[(&str, u64)]) -> Slots {
    let mut end = 0;
    let cost =
        |p: &Point| costs.iter().find(|c| nm(c.0) == p.space.name()).map_or(1, |c| u128::from(c.1));
    order
        .iter()
        .enumerate()
        .map(|(k, p)| {
            let start = end;
            end += cost(p);
            (p.clone(), (k, start, end))
        })
        .collect()
}

/// An allocation occupies its first acquire through its last acquire or hold.
fn occupancy(case: &Case, slots: &Slots, params: &Values) -> Result<Occupancy> {
    let backing: BTreeMap<_, _> = case.backing.pairs(params, LIMIT)?.into_iter().collect();
    let bytes: BTreeMap<_, _> = case.bytes.pairs(params, LIMIT)?.into_iter().collect();
    let mut spans: BTreeMap<Point, (Mark, Mark)> = BTreeMap::new();
    for (event, value) in case.acquires.pairs(params, LIMIT)? {
        let (k, start, end) = slots[&event];
        let span = spans.entry(backing[&value].clone()).or_insert(((k, start), (k, end)));
        *span = (span.0.min((k, start)), span.1.max((k, end)));
    }
    for (event, value) in case.holds.pairs(params, LIMIT)? {
        let (k, _, end) = slots[&event];
        let span = spans.get_mut(&backing[&value]).expect("every value is acquired");
        span.1 = span.1.max((k, end));
    }
    let mut result = Occupancy { memory_time: 0, live: vec![0; slots.len()] };
    for (allocation, ((first, start), (last, end))) in spans {
        let size = u128::try_from(&bytes[&allocation].coordinates[0]).expect("nonnegative");
        result.memory_time += size * (end - start);
        for live in &mut result.live[first..=last] {
            *live += size;
        }
    }
    Ok(result)
}

/// Serial work strictly between two scalar events, as for proximity rules.
fn work_between(slots: &Slots, a: &str, b: &str) -> u128 {
    let (x, y) = (slots[&scalar(a)], slots[&scalar(b)]);
    x.1.max(y.1).saturating_sub(x.2.min(y.2))
}

fn scalar(name: &str) -> Point {
    Point::new(name, Vec::<i64>::new())
}

fn permutations(items: &[Point]) -> Vec<Vec<Point>> {
    let Some((first, rest)) = items.split_first() else { return vec![vec![]] };
    let mut result = Vec::new();
    for tail in permutations(rest) {
        for i in 0..=tail.len() {
            let mut order = tail.clone();
            order.insert(i, first.clone());
            result.push(order);
        }
    }
    result
}

fn legal(problem: &Problem, order: &[Point]) -> Result<bool> {
    match problem.check_plan(Plan(vec![Step::Sequence(order.to_vec())]), &Values::new(), LIMIT) {
        Ok(_) => Ok(true),
        Err(Error::Violation { .. }) => Ok(false),
        Err(error) => Err(error),
    }
}

fn fits(search: Measured) -> Measured {
    assert!(search.summary.first_over.is_none());
    search
}

fn assert_witness(closest: &Measured, violation: &Violation) {
    let peak = &violation.peak;
    assert_eq!(closest.summary.peaks.first(), Some(peak));
    assert_eq!(violation.excess, peak.physical - violation.capacity);
    assert!(violation.retained.windows(2).all(|w| w[0].bytes >= w[1].bytes));
    assert_eq!(violation.retained.iter().map(|r| r.bytes).sum::<u128>(), peak.physical);
}

#[test]
fn memory_time_matches_exhaustive_serial_orders_in_its_tier() -> Result<()> {
    let problem: Problem = SCALAR.parse()?;
    let case = scalar_case()?;
    let mut reference = Vec::new();
    for order in permutations(&problem.domain().points(&Values::new(), LIMIT)?) {
        if legal(&problem, &order)? {
            let timing = slots(&order, case.costs);
            let time = occupancy(&case, &timing, &Values::new())?.memory_time;
            reference.push((work_between(&timing, "C", "D"), time));
        }
    }
    assert_eq!(reference.len(), 20);
    // With an empty slope every clock is one tick, and only serial order differs.
    for (near, memory, expected) in [(0, 1, (0, 58)), (1, 0, (1, 48))] {
        let rank =
            |&(gap, time): &(u128, u128)| if near < memory { (gap, time) } else { (time, gap) };
        assert_eq!(reference.iter().copied().min_by_key(rank), Some(expected));
        let strategy = SharedOptions {
            coefficients: vec![vec![]],
            max_offset: 0,
            goals: Goals::new().weigh("near", near, 1),
            ..SharedOptions::default()
        };
        let found = fits(case.solve(Some((memory, 1)), &problem, &strategy, None, LIMIT)?);
        assert_eq!((found.summary.gaps[&nm("near")].cost, found.summary.memory_time), expected);
        let plan = found.schedule.instantiate(&Values::new(), LIMIT)?;
        assert_eq!(plan.plan().0.len(), 1);
        case.assert_measured(&problem, &found)?;
    }
    Ok(())
}

#[test]
fn capacity_must_hold_at_the_worst_binding() -> Result<()> {
    let problem: Problem = GATHER.parse()?;
    let case = stream("[N]->{F[]->V[i]:0<=i<N}")?;
    let strategy =
        SharedOptions { coefficients: vec![vec![0]], max_offset: 1, ..SharedOptions::default() };
    let fitted = fits(case.solve(None, &problem, &strategy, Some(24), LIMIT)?);
    case.assert_measured(&problem, &fitted)?;
    let worst = Values::from([(nm("N"), Int::from(3))]);
    assert_eq!(
        (&fitted.summary.peaks[0].parameters, fitted.summary.peaks[0].physical),
        (&worst, 24)
    );

    // N = 1 and N = 2 fit in 16 bytes. N = 3 does not under any clock.
    let search = case.solve(None, &problem, &strategy, Some(16), LIMIT)?;
    let closest = search;
    let violation = closest.summary.first_over.as_deref().unwrap();
    assert_eq!((violation.capacity, violation.excess), (16, 8));
    assert_witness(&closest, violation);
    case.assert_measured(&problem, &closest)?;
    let mut retained = violation.retained.clone();
    retained.sort_by(|a, b| a.allocation.cmp(&b.allocation));
    let expected: Vec<_> = (0..3)
        .map(|i| Retained {
            allocation: Point::new("M", [i]),
            bytes: 8,
            holders: vec![scalar("F")],
        })
        .collect();
    assert_eq!(retained, expected);
    Ok(())
}

#[test]
fn an_unreachable_capacity_returns_the_closest_legal_clock() -> Result<()> {
    let problem: Problem = LATE.parse()?;
    let case = stream("[N]->{R[i]->V[i]:0<=i<N}")?;
    let strategy = SharedOptions { max_offset: 3, ..SharedOptions::default() };
    // `late` keeps V[0] and V[1] live together. Wider offsets retain more.
    let search = case.solve(None, &problem, &strategy, Some(8), LIMIT)?;
    let closest = search;
    let violation = closest.summary.first_over.as_deref().unwrap();
    assert_eq!((violation.capacity, violation.excess, violation.peak.physical), (8, 8, 16));
    assert_witness(&closest, violation);
    case.assert_measured(&problem, &closest)?;

    let fitted = fits(case.solve(None, &problem, &strategy, Some(16), LIMIT)?);
    assert_eq!(fitted.summary.peaks[0].physical, 16);
    case.assert_measured(&problem, &fitted)
}

#[test]
fn exhausted_limits_never_report_a_fit() -> Result<()> {
    let problem: Problem = GATHER.parse()?;
    let case = stream("[N]->{F[]->V[i]:0<=i<N}")?;
    let strategy =
        SharedOptions { coefficients: vec![vec![0]], max_offset: 1, ..SharedOptions::default() };
    let run = |strategy: &SharedOptions, limit| {
        case.solve(None, &problem, strategy, Some(24), limit).map(|_| ())
    };
    assert!(matches!(run(&strategy, 2), Err(Error::Limit(_))));
    let single = SharedOptions { budget: 1, ..strategy.clone() };
    assert!(matches!(run(&single, LIMIT), Err(Error::Limit(_))));

    let request = Request::default();
    request.run(|| run(&strategy, LIMIT))?;
    assert!(request.count(Work::MemoryEvent) > 0);
    let starved = Request::new(Some(request.total() / 2), None);
    assert!(matches!(starved.run(|| run(&strategy, LIMIT)), Err(Error::Limit(_))));
    Ok(())
}

#[test]
fn storage_search_rejects_zero_weight_and_malformed_storage() -> Result<()> {
    let problem: Problem = SCALAR.parse()?;
    let strategy =
        SharedOptions { coefficients: vec![vec![]], max_offset: 0, ..SharedOptions::default() };
    let case = scalar_case()?;
    let zero = case.solve(Some((0, 0)), &problem, &strategy, None, LIMIT);
    assert!(matches!(zero, Err(Error::Invalid(_))));

    let malformed = [
        // A pool must cover every allocation.
        Case { allocations: "{Ma[];Mb[]}".parse()?, ..scalar_case()? },
        // The rules do not order the hold `B` after the acquire `A`.
        Case { holds: "{C[]->Va[];E[]->Va[];D[]->Vb[];B[]->Va[]}".parse()?, ..scalar_case()? },
        // `X` is not an instance of the problem.
        Case { acquires: "{A[]->Va[];B[]->Vb[];X[]->Vd[]}".parse()?, ..scalar_case()? },
    ];
    for case in &malformed {
        let result = case.solve(None, &problem, &strategy, None, LIMIT);
        assert!(matches!(result, Err(Error::Invalid(_))));
    }
    Ok(())
}
