//! Finite schedules with one reusable output buffer per modeled instance.
use super::retention::replay::{Change, Span, busiest};
use super::retention::score::{Score, SlotUsage, excess};
use super::{CheckedPlan, Plan, Problem, Step};
use crate::{Error, Expr, Int, Name, Point, Result, Values, Work, invalid, runtime};
use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet};

/// Each declaration gives the size in bytes of one producer instance and
/// the required rules that read its output. Other rules still constrain order.
#[derive(Clone, Debug, Default, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Memory {
    outputs: Vec<(Name, Expr, BTreeSet<Name>)>,
    #[serde(deserialize_with = "crate::schedule::solve::capacity")]
    budget: Option<u128>,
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
        self.outputs.push((producer.into(), bytes, reads.into_iter().map(Into::into).collect()));
        self
    }

    /// Cap total reserved capacity, including idle slots.
    #[must_use]
    pub fn with_budget(mut self, bytes: u128) -> Self {
        self.budget = Some(bytes);
        self
    }

    pub(super) fn score(&self, slots: SlotUsage) -> Score {
        let excess = excess([(Int::from(slots.reserved_bytes), self.budget)]);
        Score { excess, slots: Some(slots), ..Score::default() }
    }

    pub(super) fn enforce(&self, slots: SlotUsage) -> Result<()> {
        match self.budget {
            Some(budget) if slots.reserved_bytes > budget => {
                Err(Error::MemoryBudget { budget, reserved: slots.reserved_bytes })
            }
            _ => Ok(()),
        }
    }

    /// Assign buffers to a checked execution with its original parameters and reads.
    /// No scheduling or enumeration is repeated.
    pub fn measure(&self, plan: &CheckedPlan) -> Result<MemoryPlan> {
        let plan = self.compile(plan)?.allocate(plan.clone())?;
        self.enforce(plan.usage)?;
        Ok(plan)
    }

    /// Check a concrete plan, then assign buffers without reordering events.
    pub fn analyze(
        &self,
        problem: &Problem,
        plan: Plan,
        params: &Values,
        limit: usize,
    ) -> Result<MemoryPlan> {
        self.measure(&problem.check_plan(plan, params, limit)?)
    }

    /// Compare legal serializations by peak live bytes, then pool capacity.
    /// Prefer candidates within the budget. Failure reports the smallest
    /// pool considered and does not prove infeasibility.
    /// Retain the ordinary linearization on ties. This search is heuristic.
    pub fn schedule(&self, problem: &Problem, params: &Values, limit: usize) -> Result<MemoryPlan> {
        let graph = self.prepare(problem, params, limit)?;
        let lower = graph.lower_bound();
        let mut best = graph.allocate(graph.baseline.clone())?;
        for backward in [false, true] {
            if best.reserved_bytes() == lower {
                break;
            }
            let plan = graph.greedy(backward)?;
            if plan == *graph.baseline.plan() || plan == *best.checked.plan() {
                continue;
            }
            let candidate = graph.allocate(problem.check_plan(plan, params, limit)?)?;
            if self.score(candidate.usage) < self.score(best.usage) {
                best = candidate;
            }
        }
        self.enforce(best.usage)?;
        Ok(best)
    }

    pub(super) fn prepare(
        &self,
        problem: &Problem,
        params: &Values,
        limit: usize,
    ) -> Result<Graph> {
        self.compile(&problem.linearize(params, limit)?)
    }

    fn compile(&self, checked: &CheckedPlan) -> Result<Graph> {
        let mut sizes = BTreeMap::new();
        let mut reads = Vec::new();
        for &(producer, ref bytes, ref names) in &self.outputs {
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
        let mut visits = runtime::Traversal::default();
        let mut nodes = Vec::new();
        for p in checked.events() {
            visits.step()?;
            let bytes = sizes.get(&p.space.name()).copied().unwrap_or(0);
            nodes.push(Node { bytes, ..Node::default() });
        }
        for &(i, j) in reads.into_iter().flatten() {
            visits.step()?;
            if nodes[i].users.insert(j) {
                nodes[j].inputs.push(i);
            }
        }
        Ok(Graph { baseline: checked.clone(), nodes })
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
    pub fn checked(&self) -> &CheckedPlan {
        &self.checked
    }

    pub fn peak_bytes(&self) -> u128 {
        self.usage.peak_bytes
    }

    pub fn reserved_bytes(&self) -> u128 {
        self.usage.reserved_bytes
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
    users: BTreeSet<usize>,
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

pub(super) struct Graph {
    baseline: CheckedPlan,
    nodes: Vec<Node>,
}

impl Graph {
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
            runtime::charge(Work::MemoryEvent)?;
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

    fn allocate(&self, checked: CheckedPlan) -> Result<MemoryPlan> {
        let mut launches = Vec::with_capacity(self.nodes.len());
        let mut group = 0;
        for step in &checked.plan().0 {
            let mut events: Vec<_> = step.points().iter().map(|p| (self.node(p), p)).collect();
            if matches!(step, Step::Unordered(_)) {
                // Simultaneous outputs take idle slots in descending size order.
                events.sort_unstable_by_key(|&(i, p)| (Reverse(self.nodes[i].bytes), p));
                launches.extend(events.iter().map(|&(i, _)| (group, i)));
                group += 1;
            } else {
                launches.extend((group..).zip(events.iter().map(|&(i, _)| i)));
                group += events.len();
            }
        }
        let Reservation { usage, capacities, ranges, slots } = self.reserve(launches)?;
        let outputs = self.baseline.events().zip(slots.into_iter().zip(ranges));
        let outputs: BTreeMap<_, _> = outputs.filter(|(_, (_, range))| range.bytes > 0).collect();
        Ok(MemoryPlan {
            checked,
            usage,
            capacities,
            assignments: outputs.iter().map(|(&p, &(slot, _))| (p.clone(), slot)).collect(),
            ranges: outputs.into_values().map(|(_, range)| range).collect(),
        })
    }

    /// The index of an instance in the baseline execution.
    pub(super) fn node(&self, point: &Point) -> usize {
        self.baseline.event(point)
    }

    /// Slots under a serial order of all nodes.
    pub(super) fn usage(&self, order: impl Iterator<Item = usize>) -> Result<SlotUsage> {
        Ok(self.reserve(order.enumerate())?.usage)
    }

    /// Assign slots to nodes in launch order, each with its execution group.
    /// A group allocates all its outputs before retiring any input or scratch.
    fn reserve(&self, launches: impl IntoIterator<Item = (usize, usize)>) -> Result<Reservation> {
        let mut ranges = vec![LiveRange { start: 0, end: 0, bytes: 0 }; self.nodes.len()];
        let mut outputs = Vec::new();
        for (group, i) in launches {
            runtime::charge(Work::MemoryEvent)?;
            let Node { bytes, ref inputs, .. } = self.nodes[i];
            if bytes > 0 {
                ranges[i] = LiveRange { start: group, end: group, bytes };
                outputs.push(i);
            }
            // Readers launch in group order, so the last one sets the end.
            for &input in inputs {
                ranges[input].end = group;
            }
        }
        let mut pool = Pool::default();
        let mut slots = vec![0; self.nodes.len()];
        let spans = outputs.iter().map(|&i| {
            let LiveRange { start, end, bytes } = ranges[i];
            (Span { first: start, last: end }, u128::from(bytes))
        });
        let peak = busiest(spans, |change, output| {
            let i = outputs[output];
            match change {
                Change::Start => slots[i] = pool.take(ranges[i].bytes),
                Change::End => pool.release(slots[i]),
            }
        })?;
        let usage = SlotUsage {
            peak_bytes: peak.map_or(0, |(_, bytes)| bytes),
            reserved_bytes: pool.capacities.iter().copied().map(u128::from).sum(),
        };
        Ok(Reservation { usage, capacities: pool.capacities, ranges, slots })
    }
}

/// Ranges and slots by node. A node without a buffer has a range of zero bytes.
struct Reservation {
    usage: SlotUsage,
    capacities: Vec<u64>,
    ranges: Vec<LiveRange>,
    slots: Vec<usize>,
}

#[derive(Default)]
struct Pool {
    capacities: Vec<u64>,
    /// Capacity and index of each idle slot.
    free: BTreeSet<(u64, usize)>,
}

impl Pool {
    // Smallest adequate slot, otherwise grow the largest free slot offline.
    fn take(&mut self, bytes: u64) -> usize {
        let best = self.free.range((bytes, 0)..).next().or_else(|| self.free.last());
        if let Some(&(capacity, slot)) = best {
            self.free.remove(&(capacity, slot));
            self.capacities[slot] = capacity.max(bytes);
            slot
        } else {
            self.capacities.push(bytes);
            self.capacities.len() - 1
        }
    }

    fn release(&mut self, slot: usize) {
        self.free.insert((self.capacities[slot], slot));
    }
}
