//! Finite schedules with one reusable output buffer per modeled instance.
use crate::replay::{Change, Events, Occupancy, Span, busiest};
use crate::{invalid, traverse};
use icosa::runtime::charge;
use icosa::schedule::{CheckedPlan, Plan, Step};
use icosa::{Expr, Name, Point, Problem, Result, Values, runtime::Work};
use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

/// Why [`Memory`] gives no plan.
#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    Icosa(icosa::Error),
    /// No plan that was tried fits the budget. This does not prove that none exists.
    Budget {
        budget: u128,
        /// The smallest pool considered, in bytes.
        reserved: u128,
    },
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Icosa(error) => fmt::Display::fmt(error, f),
            Self::Budget { budget, reserved } => write!(
                f,
                "smallest pool considered reserves {reserved} bytes, exceeding budget of {budget}"
            ),
        }
    }
}

impl std::error::Error for Error {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Icosa(error) => std::error::Error::source(error),
            Self::Budget { .. } => None,
        }
    }
}

impl From<icosa::Error> for Error {
    fn from(error: icosa::Error) -> Self {
        Self::Icosa(error)
    }
}

/// Each declaration gives the size in bytes of one producer instance and
/// the required rules that read its output. Other rules still constrain order.
#[derive(Clone, Debug, Default, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Memory {
    outputs: Vec<Output>,
    #[serde(deserialize_with = "crate::text::capacity")]
    budget: Option<u128>,
}

#[derive(Clone, Debug, serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct Output {
    producer: Name,
    bytes: Expr,
    reads: BTreeSet<Name>,
}

/// Bytes of one execution, compared in field order.
#[derive(Clone, Copy, Debug, Default, Eq, Ord, PartialEq, PartialOrd)]
pub(crate) struct SlotUsage {
    /// Peak live bytes of the modeled values.
    pub(crate) peak: u128,
    /// Total slot capacity, including idle slots.
    pub(crate) reserved: u128,
}

impl Memory {
    pub fn new() -> Self {
        Self::default()
    }

    /// Unread outputs occupy scratch space for the producer's execution.
    #[must_use]
    pub fn buffer(
        self,
        producer: impl Into<Name>,
        bytes: u64,
        reads: impl IntoIterator<Item = impl Into<Name>>,
    ) -> Self {
        self.buffer_expr(producer, Expr::constant(bytes), reads)
    }

    /// Resolve one positive u64 size per producer from the plan parameters.
    #[must_use]
    pub fn buffer_expr(
        mut self,
        producer: impl Into<Name>,
        bytes: Expr,
        reads: impl IntoIterator<Item = impl Into<Name>>,
    ) -> Self {
        let reads = reads.into_iter().map(Into::into).collect();
        self.outputs.push(Output { producer: producer.into(), bytes, reads });
        self
    }

    /// Cap total reserved capacity, including idle slots.
    #[must_use]
    pub fn with_budget(mut self, bytes: u128) -> Self {
        self.budget = Some(bytes);
        self
    }

    pub(crate) fn budget(&self) -> Option<u128> {
        self.budget
    }

    /// The least excess over the budget first, then the least usage.
    fn key(&self, usage: SlotUsage) -> (u128, SlotUsage) {
        (self.budget.map_or(0, |budget| usage.reserved.saturating_sub(budget)), usage)
    }

    fn enforce(&self, plan: MemoryPlan) -> std::result::Result<MemoryPlan, Error> {
        let reserved = plan.usage.reserved;
        match self.budget {
            Some(budget) if reserved > budget => Err(Error::Budget { budget, reserved }),
            _ => Ok(plan),
        }
    }

    /// Assign buffers to a checked execution with its original parameters and reads.
    /// No scheduling or enumeration is repeated.
    pub fn measure(&self, plan: &CheckedPlan) -> std::result::Result<MemoryPlan, Error> {
        self.enforce(MemoryPlan::new(&self.values(plan)?, plan.clone())?)
    }

    /// Check a concrete plan, then assign buffers without reordering events.
    pub fn analyze(
        &self,
        problem: &Problem,
        plan: Plan,
        params: &Values,
        limit: usize,
    ) -> std::result::Result<MemoryPlan, Error> {
        self.measure(&problem.check_plan(plan, params, limit)?)
    }

    /// Compare legal serializations by peak live bytes, then pool capacity.
    /// Prefer candidates within the budget.
    /// Retain the ordinary linearization on ties. This search is heuristic.
    pub fn schedule(
        &self,
        problem: &Problem,
        params: &Values,
        limit: usize,
    ) -> std::result::Result<MemoryPlan, Error> {
        let baseline = problem.linearize(params, limit)?;
        let values = self.values(&baseline)?;
        let graph = Graph::new(&baseline, &values);
        let lower = graph.lower_bound();
        let mut best = MemoryPlan::new(&values, baseline.clone())?;
        for backward in [false, true] {
            if best.reserved_bytes() == lower {
                break;
            }
            let plan = graph.greedy(backward)?;
            if plan == *baseline.plan() || plan == *best.checked.plan() {
                continue;
            }
            let candidate = MemoryPlan::new(&values, problem.check_plan(plan, params, limit)?)?;
            if self.key(candidate.usage) < self.key(best.usage) {
                best = candidate;
            }
        }
        self.enforce(best)
    }

    /// Each output as a value that its producer acquires and its listed reads hold, among all
    /// events of the plan. The readers of one output come in plan order.
    pub(crate) fn values(&self, checked: &CheckedPlan) -> Result<Events> {
        let mut sizes = BTreeMap::new();
        let mut reads = Vec::new();
        for &Output { producer, ref bytes, reads: ref names } in &self.outputs {
            let orders = checked.orders_from(producer)?;
            let bytes = u64::try_from(bytes.evaluate(checked.parameters())?)
                .map_err(|_| invalid(format!("buffer size for {producer} must fit u64")))?;
            if bytes == 0 || sizes.insert(producer, bytes).is_some() {
                return Err(invalid(format!("duplicate or zero-sized buffer for {producer}")));
            }
            for name in names {
                let pairs = orders.get(name).ok_or_else(|| {
                    invalid(format!("expected a required read from {producer} in {name}"))
                })?;
                reads.push(pairs);
            }
        }
        let points: Vec<_> = checked.events().cloned().collect();
        traverse(points.len() + reads.iter().map(|pairs| pairs.len()).sum::<usize>())?;
        let mut readers = vec![Vec::new(); points.len()];
        for &(event, reader) in reads.into_iter().flatten() {
            readers[event].push(reader);
        }
        let mut values = Vec::new();
        for (event, mut readers) in readers.into_iter().enumerate() {
            if let Some(&bytes) = sizes.get(&points[event].space.name()) {
                readers.sort_unstable();
                readers.dedup();
                values.push((event, u128::from(bytes), readers));
            }
        }
        Ok(Events::unshared(points, values))
    }
}

/// Inclusive execution groups occupied by a producer's logical output.
/// Groups start at zero. Each sequential event advances one group, while
/// all events in an unordered step share a group.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LiveRange {
    pub start: usize,
    pub end: usize,
    pub bytes: u64,
}

/// Buffer numbers index the capacities vector. Peak live bytes count logical
/// values, while reserved bytes count the entire reusable storage pool.
#[derive(Debug)]
pub struct MemoryPlan {
    checked: CheckedPlan,
    usage: SlotUsage,
    capacities: Vec<u64>,
    assignments: BTreeMap<Point, usize>,
    ranges: Vec<LiveRange>,
}

impl MemoryPlan {
    /// Assign slots to `values` in the order of `checked`. An unordered step is one group.
    fn new(values: &Events, checked: CheckedPlan) -> Result<Self> {
        let mut groups = BTreeMap::new();
        let mut group = 0;
        for step in &checked.plan().0 {
            let points = step.points();
            if matches!(step, Step::Unordered(_)) {
                groups.extend(points.iter().map(|point| (point, group)));
                group += 1;
            } else {
                groups.extend(points.iter().zip(group..));
                group += points.len();
            }
        }
        let steps = values.locate(|point| Ok::<_, icosa::Error>(Span::at(groups[point])))?;
        let Slots { usage, capacities, outputs, .. } = Slots::assign(&values.occupy(steps)?)?;
        let outputs: BTreeMap<_, _> =
            outputs.into_iter().map(|(point, range, slot)| (point, (range, slot))).collect();
        Ok(Self {
            usage,
            capacities,
            assignments: outputs.iter().map(|(&p, &(_, slot))| (p.clone(), slot)).collect(),
            ranges: outputs.into_values().map(|(range, _)| range).collect(),
            checked,
        })
    }

    pub fn checked(&self) -> &CheckedPlan {
        &self.checked
    }

    pub fn peak_bytes(&self) -> u128 {
        self.usage.peak
    }

    pub fn reserved_bytes(&self) -> u128 {
        self.usage.reserved
    }

    pub fn capacities(&self) -> &[u64] {
        &self.capacities
    }

    pub fn assignments(&self) -> &BTreeMap<Point, usize> {
        &self.assignments
    }

    /// Producer outputs in point order, including single-group scratch.
    pub fn live_ranges(&self) -> impl Iterator<Item = (&Point, LiveRange)> {
        self.assignments.keys().zip(self.ranges.iter().copied())
    }
}

#[derive(Default)]
struct Node {
    bytes: u64,
    inputs: Vec<usize>,
    /// The distinct readers.
    users: Vec<usize>,
}

type Priority = (i128, i128, usize);

impl Node {
    // The rank of a finished reader is no longer used.
    fn credit_users(&self, backward: bool, rank: &mut [Priority], ready: &mut BTreeSet<Priority>) {
        for &j in &self.users {
            let queued = ready.remove(&rank[j]);
            rank[j].0 -= i128::from(self.bytes);
            if backward {
                rank[j].1 -= i128::from(self.bytes);
            }
            if queued {
                ready.insert(rank[j]);
            }
        }
    }
}

/// The events of a baseline plan with their buffers, for a greedy reordering.
struct Graph<'a> {
    baseline: &'a CheckedPlan,
    nodes: Vec<Node>,
}

impl<'a> Graph<'a> {
    fn new(baseline: &'a CheckedPlan, values: &Events) -> Self {
        let mut nodes: Vec<_> = baseline.events().map(|_| Node::default()).collect();
        for (producer, bytes, readers) in values.values() {
            nodes[producer].bytes = size(bytes);
            nodes[producer].users = readers.to_vec();
            for &reader in readers {
                nodes[reader].inputs.push(producer);
            }
        }
        Self { baseline, nodes }
    }

    fn input_bytes(&self, node: &Node) -> i128 {
        node.inputs.iter().map(|&a| i128::from(self.nodes[a].bytes)).sum()
    }

    // Each event must hold all its inputs together with its output.
    fn lower_bound(&self) -> u128 {
        self.nodes
            .iter()
            .map(|n| self.input_bytes(n).unsigned_abs() + u128::from(n.bytes))
            .max()
            .unwrap_or(0)
    }

    // Minimize the change in bytes across the boundary of the prefix or
    // suffix. Break ties by newly allocated bytes and then baseline order.
    fn priority(&self, i: usize, backward: bool) -> Priority {
        let n = &self.nodes[i];
        let output = if n.users.is_empty() { 0 } else { i128::from(n.bytes) };
        if backward {
            let inputs = self.input_bytes(n);
            (inputs - output, inputs, i)
        } else {
            let released: i128 = n
                .inputs
                .iter()
                .filter(|&&a| self.nodes[a].users.len() == 1)
                .map(|&a| i128::from(self.nodes[a].bytes))
                .sum();
            (output - released, i128::from(n.bytes), i)
        }
    }

    fn greedy(&self, backward: bool) -> Result<Plan> {
        let points: Vec<_> = self.baseline.events().collect();
        let count = points.len();
        let mut degree = vec![0usize; count];
        let mut next = vec![vec![]; count];
        for (a, b) in self.baseline.dependencies() {
            let (i, j) = if backward { (b, a) } else { (a, b) };
            next[i].push(j);
            degree[j] += 1;
        }
        let mut rank: Vec<_> = (0..count).map(|i| self.priority(i, backward)).collect();
        let mut ready: BTreeSet<_> =
            rank.iter().copied().filter(|&(_, _, i)| degree[i] == 0).collect();
        let mut remaining: Vec<_> = self.nodes.iter().map(|n| n.users.len()).collect();
        let mut steps = Vec::new();
        while let Some((_, _, i)) = ready.pop_first() {
            charge(Work::Caller, 1)?;
            steps.push(Step::Sequence(vec![points[i].clone()]));
            for &a in &self.nodes[i].inputs {
                let value = &self.nodes[a];
                remaining[a] -= 1;
                // Forward, credit the last reader. Backward, the first
                // reader has already made this input live for all others.
                let trigger = if backward { value.users.len() - 1 } else { 1 };
                if remaining[a] == trigger {
                    value.credit_users(backward, &mut rank, &mut ready);
                }
            }
            for &j in &next[i] {
                degree[j] -= 1;
                if degree[j] == 0 {
                    ready.insert(rank[j]);
                }
            }
        }
        if backward {
            steps.reverse();
        }
        Ok(Plan(steps))
    }
}

fn size(bytes: u128) -> u64 {
    u64::try_from(bytes).expect("every buffer size comes from a u64")
}

/// A reusable slot for each output of one execution.
pub(crate) struct Slots<'e> {
    pub(crate) usage: SlotUsage,
    /// The first step at which every slot has its final capacity, or none without outputs.
    pub(crate) reserved_at: Option<usize>,
    capacities: Vec<u64>,
    outputs: Vec<(&'e Point, LiveRange, usize)>,
}

impl<'e> Slots<'e> {
    /// A step allocates all its outputs, the largest first, before it retires any.
    pub(crate) fn assign(live: &Occupancy<'e, usize>) -> Result<Self> {
        let ranges = live.allocations().map(|(point, bytes, Span { first, last })| {
            (point, LiveRange { start: first, end: last, bytes: size(bytes) }, 0)
        });
        let mut outputs: Vec<_> = ranges.collect();
        outputs.sort_unstable_by_key(|&(point, range, _)| (Reverse(range.bytes), point));
        let spans: Vec<_> = outputs
            .iter()
            .map(|(_, x, _)| (Span { first: x.start, last: x.end }, u128::from(x.bytes)))
            .collect();
        let mut pool = Pool::default();
        let mut reserved_at = None;
        let peak = busiest(spans, |change, i| {
            let (_, range, slot) = &mut outputs[i];
            match change {
                Change::Start => {
                    let (found, grown) = pool.take(range.bytes);
                    *slot = found;
                    if grown {
                        reserved_at = Some(range.start);
                    }
                }
                Change::End => pool.release(*slot),
            }
        })?;
        let usage = SlotUsage {
            peak: peak.map_or(0, |(_, bytes)| bytes),
            reserved: pool.capacities.iter().copied().map(u128::from).sum(),
        };
        Ok(Self { usage, reserved_at, capacities: pool.capacities, outputs })
    }
}

#[derive(Default)]
struct Pool {
    capacities: Vec<u64>,
    /// Capacity and index of each idle slot.
    free: BTreeSet<(u64, usize)>,
}

impl Pool {
    /// The smallest adequate slot, otherwise grow the largest free slot offline. Also says
    /// whether the total capacity grew.
    fn take(&mut self, bytes: u64) -> (usize, bool) {
        let best = self.free.range((bytes, 0)..).next().or_else(|| self.free.last());
        if let Some(&(capacity, slot)) = best {
            self.free.remove(&(capacity, slot));
            self.capacities[slot] = capacity.max(bytes);
            (slot, bytes > capacity)
        } else {
            self.capacities.push(bytes);
            (self.capacities.len() - 1, true)
        }
    }

    fn release(&mut self, slot: usize) {
        self.free.insert((self.capacities[slot], slot));
    }
}
