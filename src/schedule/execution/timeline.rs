//! Deterministic nonpreemptive execution under caller-supplied costs.
//! Priority decides which ready event goes first. Only dependencies
//! prescribe order, so include barriers and queue ordering in the graph.
use crate::runtime::{self, Traversal};
use crate::schedule::retention::{
    PreparedStorage,
    replay::{Events, Occupancy, Span},
};
use crate::{Name, Point, Result, Values, Work, invalid};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

type Demands = BTreeMap<Name, u64>;

/// All demands are held together for the entire duration in model time units.
/// An empty demand map permits unconstrained overlap. Durations may be zero.
#[derive(Clone, Debug, PartialEq, Eq, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Task {
    pub duration: u64,
    #[serde(deserialize_with = "crate::schedule::solve::named")]
    pub demands: BTreeMap<Name, u64>,
}

/// Finite renewable resources, for example compute units or transfer links.
/// A point override replaces its entire statement task.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Resources {
    pub capacities: BTreeMap<Name, u64>,
    pub tasks: BTreeMap<Name, Task>,
    pub overrides: BTreeMap<Point, Task>,
}

/// A nonempty half-open interval with unused capacity.
#[derive(serde::Serialize, Clone, Copy, Debug, PartialEq, Eq)]
pub struct Idle {
    #[serde(serialize_with = "crate::schedule::solve::decimal")]
    pub start: u128,
    #[serde(serialize_with = "crate::schedule::solve::decimal")]
    pub end: u128,
    pub free: u64,
}

/// Timing and storage measurements for one execution. Event indices refer
/// to the supplied priority order. Resource idle and memory-time integrate
/// unused capacity and retained physical bytes respectively.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Timeline {
    pub starts: Vec<u128>,
    pub ends: Vec<u128>,
    pub makespan: u128,
    /// One chain of dependencies and resource handoffs spanning the run.
    pub critical_path: Vec<usize>,
    pub idle: BTreeMap<Name, u128>,
    pub idle_intervals: BTreeMap<Name, Vec<Idle>>,
    pub peaks: BTreeMap<Name, u128>,
    /// Earliest physical peak per pool. Unpopulated pools have no time.
    pub peak_times: BTreeMap<Name, u128>,
    pub memory_time: u128,
}

impl Resources {
    pub(super) fn validate(&self) -> Result<()> {
        if self.capacities.values().any(|&n| n == 0) {
            return Err(invalid("resource capacities must be positive"));
        }
        let mut visits = Traversal::default();
        for task in self.tasks.values().chain(self.overrides.values()) {
            visits.add(task.demands.len() + 1)?;
            for (&name, &n) in &task.demands {
                if n == 0 || self.capacities.get(&name).is_none_or(|&cap| n > cap) {
                    return Err(invalid(format!("invalid demand for resource {name}")));
                }
            }
        }
        Ok(())
    }

    /// Run a topologically ordered priority list. Edges are pairs of event
    /// indices. At each completion, release the resources of all finished
    /// events, then launch the earliest ready task whose demands fit.
    ///
    /// Storage occupies both endpoints, including scratch and tied releases.
    /// The optional storage argument supplies the binding and enumeration
    /// limit. Pool capacities are measured separately from resource demands.
    pub fn run(
        &self,
        order: &[Point],
        edges: &[(usize, usize)],
        storage: Option<(&PreparedStorage, &Values, usize)>,
    ) -> Result<Timeline> {
        self.validate()?;
        let mut visits = Traversal::default();
        let mut index = BTreeMap::new();
        for (i, point) in order.iter().enumerate() {
            visits.step()?;
            if index.insert(point, i).is_some() || point.space.arity() != point.coordinates.len() {
                return Err(invalid(format!("invalid or repeated timed event {point}")));
            }
        }
        let Some((storage, params, limit)) = storage else {
            return Ok(self.simulate(order, edges, None)?.0);
        };
        let events = Events::new(storage.model(), params, limit)?;
        let position = |point: &Point| {
            let missing = || invalid(format!("missing time for storage event {point}"));
            index.get(point).copied().ok_or_else(missing)
        };
        let positions = events.locate(position)?;
        Ok(self.simulate(order, edges, Some((&events, positions)))?.0)
    }

    pub(super) fn task(&self, point: &Point) -> Result<&Task> {
        let task = self.overrides.get(point).or_else(|| self.tasks.get(&point.space.name()));
        task.ok_or_else(|| invalid(format!("missing task for {point}")))
    }

    /// Run distinct events on validated resources. Storage comes with the
    /// position of each of its events. Also returns the launch position of each
    /// event.
    pub(super) fn simulate(
        &self,
        order: &[Point],
        edges: &[(usize, usize)],
        storage: Option<(&Events, Vec<usize>)>,
    ) -> Result<(Timeline, Vec<usize>)> {
        runtime::charge_many(Work::Scan, order.len())?;
        let tasks = order.iter().map(|point| self.task(point)).collect::<Result<Vec<_>>>()?;
        let (mut result, launches) = Simulation::new(&self.capacities, &tasks, edges)?.run()?;
        if edges.iter().any(|&(i, j)| result.ends[i] > result.starts[j]) {
            return Err(invalid("timed execution violates a required order"));
        }
        if let Some((events, positions)) = storage {
            let live = result.occupy(events, positions)?;
            result.memory_time = live.memory_time(|span| span.last - span.first)?;
            for peak in live.peaks(None)? {
                result.peaks.insert(peak.pool, peak.physical);
                result.peak_times.extend(peak.step.map(|tick| (peak.pool, tick)));
            }
        }
        Ok((result, launches))
    }
}

impl Timeline {
    /// Live storage in elapsed ticks, given the position of each storage event.
    pub(super) fn occupy<'e>(
        &self,
        events: &'e Events,
        positions: Vec<usize>,
    ) -> Result<Occupancy<'e, u128>> {
        let span = |i: usize| Span { first: self.starts[i], last: self.ends[i] };
        events.occupy(positions.into_iter().map(span).collect())
    }
}

// Free units carry the index of the task that last held them. Consume the
// longest-free units first, without materializing one entry per unit.
struct Capacity {
    free: u64,
    sources: VecDeque<(u64, Option<usize>)>,
    since: u128,
    idle: Vec<Idle>,
    total: u128,
}

impl Capacity {
    fn new(n: u64) -> Self {
        Self { free: n, sources: VecDeque::from([(n, None)]), since: 0, idle: Vec::new(), total: 0 }
    }

    fn account(&mut self, now: u128) -> Result<()> {
        let start = std::mem::replace(&mut self.since, now);
        if self.free == 0 || now == start {
            return Ok(());
        }
        self.total = (now - start)
            .checked_mul(u128::from(self.free))
            .and_then(|cost| self.total.checked_add(cost))
            .ok_or_else(|| invalid("resource idle time overflows u128"))?;
        if let Some(last) = self.idle.last_mut()
            && last.end == start
            && last.free == self.free
        {
            last.end = now;
        } else {
            self.idle.push(Idle { start, end: now, free: self.free });
        }
        Ok(())
    }

    fn take(&mut self, now: u128, mut n: u64) -> Result<Option<usize>> {
        self.account(now)?;
        self.free -= n;
        let mut previous = None;
        while n > 0 {
            let (units, owner) = self.sources.front_mut().expect("checked free capacity");
            let used = n.min(*units);
            previous = *owner;
            n -= used;
            *units -= used;
            if *units == 0 {
                self.sources.pop_front();
            }
        }
        Ok(previous)
    }

    fn release(&mut self, now: u128, n: u64, event: usize) -> Result<()> {
        self.account(now)?;
        self.free += n;
        self.sources.push_back((n, Some(event)));
        Ok(())
    }
}

struct Simulation<'a> {
    tasks: &'a [&'a Task],
    capacity: BTreeMap<Name, Capacity>,
    after: Vec<Vec<usize>>,
    remaining: Vec<usize>,
    // Tasks with equal demands always fit together or fail together when
    // tested individually. Only the earliest ready event in each group competes.
    ready: BTreeMap<&'a Demands, BTreeSet<usize>>,
    running: BTreeSet<(u128, usize)>,
    parent: Vec<Option<usize>>,
    result: Timeline,
    visits: Traversal,
}

impl<'a> Simulation<'a> {
    fn new(
        capacities: &BTreeMap<Name, u64>,
        tasks: &'a [&'a Task],
        edges: &[(usize, usize)],
    ) -> Result<Self> {
        let n = tasks.len();
        let mut after = vec![vec![]; n];
        let mut remaining = vec![0; n];
        let mut visits = Traversal::default();
        for &(i, j) in edges {
            visits.step()?;
            if i >= j || j >= n {
                return Err(invalid("expected forward dependency in timed event order"));
            }
            after[i].push(j);
            remaining[j] += 1;
        }
        let mut ready = BTreeMap::<_, BTreeSet<usize>>::new();
        for (i, task) in tasks.iter().enumerate() {
            if remaining[i] == 0 {
                ready.entry(&task.demands).or_default().insert(i);
            }
        }
        Ok(Self {
            tasks,
            capacity: capacities.iter().map(|(&k, &v)| (k, Capacity::new(v))).collect(),
            after,
            remaining,
            ready,
            running: BTreeSet::new(),
            parent: vec![None; n],
            result: Timeline { starts: vec![0; n], ends: vec![0; n], ..Timeline::default() },
            visits,
        })
    }

    fn complete(&mut self, now: u128) -> Result<()> {
        while let Some(&(end, i)) = self.running.first()
            && end == now
        {
            self.running.pop_first();
            for (name, &n) in &self.tasks[i].demands {
                self.capacity.get_mut(name).unwrap().release(now, n, i)?;
            }
            for &j in &self.after[i] {
                self.remaining[j] -= 1;
                if self.remaining[j] == 0 {
                    self.parent[j] = Some(i);
                    self.ready.entry(&self.tasks[j].demands).or_default().insert(j);
                }
            }
        }
        Ok(())
    }

    fn next_ready(&mut self) -> Result<Option<usize>> {
        let mut best = None;
        for (&demand, group) in &self.ready {
            self.visits.add(1 + demand.len())?;
            let first = *group.first().unwrap();
            if best.is_none_or(|i| first < i)
                && demand.iter().all(|(name, &n)| n <= self.capacity[name].free)
            {
                best = Some(first);
            }
        }
        Ok(best)
    }

    fn start(&mut self, now: u128, i: usize) -> Result<()> {
        let task = self.tasks[i];
        let group = self.ready.get_mut(&task.demands).unwrap();
        group.remove(&i);
        if group.is_empty() {
            self.ready.remove(&task.demands);
        }
        for (name, &n) in &task.demands {
            let source = self.capacity.get_mut(name).unwrap().take(now, n)?;
            if let Some(j) = source
                && self.result.ends[j] == now
            {
                self.parent[i] = Some(j);
            }
        }
        let end = now
            .checked_add(u128::from(task.duration))
            .ok_or_else(|| invalid("elapsed time overflows u128"))?;
        self.result.starts[i] = now;
        self.result.ends[i] = end;
        self.running.insert((end, i));
        Ok(())
    }

    fn run(mut self) -> Result<(Timeline, Vec<usize>)> {
        let mut now = 0;
        let mut launches = vec![0; self.tasks.len()];
        let mut started = 0;
        loop {
            self.complete(now)?;
            if let Some(i) = self.next_ready()? {
                self.start(now, i)?;
                launches[i] = started;
                started += 1;
            } else if let Some(&(next, _)) = self.running.first() {
                now = next;
            } else {
                break;
            }
        }
        self.result.makespan = now;
        if let Some(last) = self.result.ends.iter().position(|&end| end == now) {
            self.result.critical_path =
                std::iter::successors(Some(last), |&i| self.parent[i]).collect();
            self.result.critical_path.reverse();
        }
        for (name, mut capacity) in self.capacity {
            capacity.account(now)?;
            self.result.idle.insert(name, capacity.total);
            self.result.idle_intervals.insert(name, capacity.idle);
        }
        Ok((self.result, launches))
    }
}
