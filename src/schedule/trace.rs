use super::{DependenceWitness, Kind, Problem, order, required};
use crate::{Error, Int, Name, Point, Relation, Result, Values, invalid};
use std::cmp::Ordering;
use std::collections::BTreeMap;
use std::fmt::Write;
use std::sync::Arc;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Step {
    Sequence(Vec<Point>),
    Unordered(Vec<Point>),
}

impl Step {
    pub fn points(&self) -> &[Point] {
        match self {
            Self::Sequence(v) | Self::Unordered(v) => v,
        }
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Plan(pub Vec<Step>);

#[derive(Clone, Copy, Debug)]
struct Position {
    step: usize,
    event: usize,
}

type Positions = BTreeMap<Point, Position>;
type Edges = Vec<(usize, usize)>;
type Orders = BTreeMap<Name, BTreeMap<Name, Edges>>;

impl Plan {
    /// One step for each value of the first time coordinate. Sort the points of a step by
    /// their other coordinates, then by rank.
    pub(super) fn timed(mut keyed: Vec<(Vec<Int>, usize, Point)>) -> Self {
        keyed.sort_unstable();
        let ticks = keyed.chunk_by(|(a, ..), (b, ..)| a.first() == b.first());
        let sizes: Vec<_> = ticks.map(<[_]>::len).collect();
        let mut points = keyed.into_iter().map(|(_, _, point)| point);
        let step = |size| Step::Sequence(points.by_ref().take(size).collect());
        Self(sizes.into_iter().map(step).collect())
    }

    fn compare(&self, a: Position, b: Position) -> Ordering {
        if a.step == b.step && matches!(self.0[a.step], Step::Unordered(_)) {
            Ordering::Equal
        } else {
            a.event.cmp(&b.event)
        }
    }

    fn positions(&self) -> Result<Positions> {
        let mut pos = Positions::new();
        for (i, step) in self.0.iter().enumerate() {
            if step.points().is_empty() {
                return Err(invalid("empty step"));
            }
            for p in step.points() {
                let position = Position { step: i, event: pos.len() };
                if pos.insert(p.clone(), position).is_some() {
                    return Err(invalid(format!("duplicate {p}")));
                }
            }
        }
        Ok(pos)
    }
}

/// The most distant pair of a nonempty preference. Alignment requires gap zero.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Observation {
    pub gap: usize,
    pub pair: (Point, Point),
}

/// An immutable execution with its checked orders and parameter assignment.
#[derive(Clone, Debug)]
pub struct CheckedPlan(Arc<Checked>);

#[derive(Debug)]
struct Checked {
    plan: Plan,
    // Source statement, then rule name. Empty entries preserve declarations.
    orders: Orders,
    positions: Positions,
    observations: BTreeMap<Name, Observation>,
    parameters: Values,
    limit: usize,
}

impl CheckedPlan {
    pub fn plan(&self) -> &Plan {
        &self.0.plan
    }
    /// Take the concrete plan, copying only if another handle shares it.
    pub fn into_plan(self) -> Plan {
        match Arc::try_unwrap(self.0) {
            Ok(checked) => checked.plan,
            Err(shared) => shared.plan.clone(),
        }
    }
    pub fn observations(&self) -> &BTreeMap<Name, Observation> {
        &self.0.observations
    }

    /// Event indices identify points even within an unordered step.
    pub(super) fn events(&self) -> impl Iterator<Item = &Point> {
        self.plan().0.iter().flat_map(Step::points)
    }

    pub(super) fn event(&self, point: &Point) -> usize {
        self.0.positions[point].event
    }

    pub(super) fn parameters(&self) -> &Values {
        &self.0.parameters
    }

    pub(super) fn orders_from(&self, producer: Name) -> Result<&BTreeMap<Name, Edges>> {
        self.0.orders.get(&producer).ok_or_else(|| invalid(format!("unknown producer {producer}")))
    }

    pub(super) fn dependencies(&self) -> impl Iterator<Item = (usize, usize)> {
        self.0.orders.values().flat_map(|rules| rules.values().flatten().copied())
    }

    pub fn guarantees(&self, request: &Relation) -> Result<bool> {
        let mut ordered = true;
        for (a, b) in request.pairs(&self.0.parameters, self.0.limit)? {
            let (Some(x), Some(y)) = (self.0.positions.get(&a), self.0.positions.get(&b)) else {
                return Err(invalid("order query outside domain"));
            };
            ordered &= self.plan().compare(*x, *y).is_lt();
        }
        Ok(ordered)
    }

    /// Emit a self-contained Rust program for this fixed input. Choose one
    /// serialization of unordered work without changing the plan's guarantees.
    pub fn rust(&self) -> String {
        let mut program =
            String::from("pub fn run(mut emit: impl FnMut(usize, &str, &[&str])) {\n");
        for (i, step) in self.plan().0.iter().enumerate() {
            for point in step.points() {
                let coordinates: Vec<_> =
                    point.coordinates.iter().map(ToString::to_string).collect();
                let name = point.space.name().to_string();
                writeln!(program, "    emit({i}, {name:?}, &{coordinates:?});").unwrap();
            }
        }
        program.push_str(
            r#"}
fn main() {
    run(|i, name, axes| println!("{i} {name}[{}]", axes.join(",")));
}
"#,
        );
        program
    }
}

impl Problem {
    /// Validate exactly-once coverage and all required orders for fixed parameters.
    /// The same limit caps domain size and total rule pairs, independently.
    pub fn check_plan(&self, plan: Plan, parameters: &Values, limit: usize) -> Result<CheckedPlan> {
        check(self.domain(), self.rules(), plan, parameters, limit)
    }

    /// Find a legal serialization of a finite problem, or return a named cycle.
    pub fn linearize(&self, parameters: &Values, limit: usize) -> Result<CheckedPlan> {
        self.check_plan(self.serialization(parameters, limit)?, parameters, limit)
    }

    /// Place each event in the earliest group allowed by its predecessors.
    /// Events in one group are unordered. Preferences do not constrain these groups.
    pub fn wavefronts(&self, parameters: &Values, limit: usize) -> Result<CheckedPlan> {
        let serial = self.linearize(parameters, limit)?;
        // Edges point forward, so in this order each source has its final group.
        let mut edges: Vec<_> = serial.dependencies().collect();
        edges.sort_unstable();
        let mut group = vec![0usize; serial.0.positions.len()];
        for (from, to) in edges {
            group[to] = group[to].max(group[from] + 1);
        }
        let mut waves = vec![Vec::new(); group.iter().max().map_or(0, |last| last + 1)];
        for (point, &wave) in serial.events().zip(&group) {
            waves[wave].push(point.clone());
        }
        let plan = Plan(waves.into_iter().map(Step::Unordered).collect());
        self.check_plan(plan, parameters, limit)
    }

    pub(super) fn serialization(&self, parameters: &Values, limit: usize) -> Result<Plan> {
        let nodes = self.domain().points(parameters, limit)?;
        let mut remaining = limit;
        let mut edges = Vec::new();
        let mut names = BTreeMap::new();
        for rule in required(self.rules()) {
            for pair in rule.take_pairs(parameters, &mut remaining)? {
                names.insert(pair.clone(), rule.name);
                edges.push(pair);
            }
        }
        let ordered = order(nodes, &edges).map_err(|cycle| {
            let edges = cycle.windows(2).map(|pair| {
                let key = (pair[0].clone(), pair[1].clone());
                let rule = names[&key];
                (key.0, rule, key.1)
            });
            Error::Cycle(edges.collect())
        })?;
        let steps = ordered.into_iter().map(|p| Step::Sequence(vec![p])).collect();
        Ok(Plan(steps))
    }
}

pub(super) fn check(
    instances: &crate::Set,
    rules: &[super::Rule],
    plan: Plan,
    parameters: &Values,
    limit: usize,
) -> Result<CheckedPlan> {
    let positions = plan.positions()?;
    let domain = instances.points(parameters, limit)?;
    if !positions.keys().eq(&domain) {
        return Err(invalid("plan does not cover exactly the domain"));
    }
    let mut observations: BTreeMap<Name, Observation> = BTreeMap::new();
    let mut orders: Orders =
        instances.spaces().map(|space| (space.name(), BTreeMap::new())).collect();
    let mut remaining = limit;
    for rule in rules {
        if rule.kind == Kind::Before {
            for pair in rule.pairs.pair_views() {
                orders.entry(pair.source.name()).or_default().entry(rule.name).or_default();
            }
        }
        for (a, b) in rule.take_pairs(parameters, &mut remaining)? {
            let (x, y) = (positions[&a], positions[&b]);
            if rule.kind == Kind::Before {
                let order = plan.compare(x, y);
                if !order.is_lt() {
                    let unordered = order.is_eq() && a != b;
                    let pair = (a, b, parameters.clone());
                    return Err(DependenceWitness::new(rule.name, pair).violation(unordered));
                }
                let produced = orders.entry(a.space.name()).or_default();
                produced.entry(rule.name).or_default().push((x.event, y.event));
            } else {
                let gap = x.step.abs_diff(y.step);
                if observations.get(&rule.name).is_none_or(|v| v.gap < gap) {
                    observations.insert(rule.name, Observation { gap, pair: (a, b) });
                }
            }
        }
    }
    Ok(CheckedPlan(Arc::new(Checked {
        plan,
        orders,
        positions,
        observations,
        parameters: parameters.clone(),
        limit,
    })))
}
