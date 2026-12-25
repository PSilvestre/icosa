use super::{DependenceWitness, Kind, OrderFailure, Problem, Rule, order};
use crate::{Error, Int, Name, Point, Relation, Result, Values, invalid};
use std::cmp::Ordering;
use std::collections::BTreeMap;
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

    /// The events in plan order. Their positions here are the indices of
    /// [`Self::dependencies`]. Events of an unordered step have indices too.
    pub fn events(&self) -> impl Iterator<Item = &Point> {
        self.plan().0.iter().flat_map(Step::points)
    }

    /// The binding of this execution.
    pub fn parameters(&self) -> &Values {
        &self.0.parameters
    }

    /// The required pairs from each event of `producer` to a later one, by rule. A rule from this
    /// statement without pairs at this binding has an empty list.
    pub fn orders_from(&self, producer: Name) -> Result<&BTreeMap<Name, Vec<(usize, usize)>>> {
        self.0.orders.get(&producer).ok_or_else(|| invalid(format!("unknown producer {producer}")))
    }

    /// The pairs of every required rule. A pair of two rules occurs twice.
    pub fn dependencies(&self) -> impl Iterator<Item = (usize, usize)> {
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
}

impl Problem {
    /// Validate exactly-once coverage and all required orders for fixed parameters.
    /// The same limit caps domain size and total rule pairs, independently.
    pub fn check_plan(&self, plan: Plan, parameters: &Values, limit: usize) -> Result<CheckedPlan> {
        Finite::new(self, parameters, limit)?.with_preferences()?.check(plan)
    }

    /// Find a legal serialization of a finite problem, or return a named cycle.
    pub fn linearize(&self, parameters: &Values, limit: usize) -> Result<CheckedPlan> {
        let finite = Finite::new(self, parameters, limit)?;
        let plan = finite.serialize()?;
        finite.with_preferences()?.check(plan)
    }

    /// Place each event in the earliest group allowed by its predecessors.
    /// Events in one group are unordered. Preferences do not constrain these groups.
    pub fn wavefronts(&self, parameters: &Values, limit: usize) -> Result<CheckedPlan> {
        let finite = Finite::new(self, parameters, limit)?;
        let plan = finite.serialize()?;
        let finite = finite.with_preferences()?;
        let serial = finite.check(plan)?;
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
        finite.check(Plan(waves.into_iter().map(Step::Unordered).collect()))
    }

    pub(super) fn serialization(&self, parameters: &Values, limit: usize) -> Result<Plan> {
        Finite::new(self, parameters, limit)?.serialize()
    }
}

/// The required orders of a problem at one binding, and its preferences on request.
struct Finite<'a> {
    problem: &'a Problem,
    /// All instances in point order.
    points: Vec<Point>,
    rules: Vec<(&'a Rule, Vec<(Point, Point)>)>,
    parameters: &'a Values,
    limit: usize,
    /// The pairs that the other rules can still have.
    remaining: usize,
}

impl<'a> Finite<'a> {
    fn new(problem: &'a Problem, parameters: &'a Values, limit: usize) -> Result<Self> {
        let points = problem.domain().points(parameters, limit)?;
        let rules = Vec::with_capacity(problem.rules().len());
        let finite = Self { problem, points, rules, parameters, limit, remaining: limit };
        finite.with_rules(|kind| kind == Kind::Before)
    }

    fn with_preferences(self) -> Result<Self> {
        self.with_rules(|kind| kind != Kind::Before)
    }

    fn with_rules(mut self, selected: impl Fn(Kind) -> bool) -> Result<Self> {
        for rule in self.problem.rules().iter().filter(|rule| selected(rule.kind)) {
            let pairs = rule.take_pairs(self.parameters, &mut self.remaining)?;
            self.rules.push((rule, pairs));
        }
        Ok(self)
    }

    fn serialize(&self) -> Result<Plan> {
        let edges: Vec<_> = self.rules.iter().flat_map(|(_, pairs)| pairs).cloned().collect();
        let ordered = order(self.points.iter().cloned(), &edges).map_err(|cycle| {
            let edges = cycle.windows(2).map(|pair| {
                let holds = |(a, b): &(Point, Point)| *a == pair[0] && *b == pair[1];
                let mut rules = self.rules.iter();
                let found = rules.rfind(|(_, pairs)| pairs.iter().any(holds));
                let (rule, _) = found.expect("a cycle follows required pairs");
                (pair[0].clone(), rule.name, pair[1].clone())
            });
            Error::Cycle(edges.collect())
        })?;
        Ok(Plan(ordered.into_iter().map(|p| Step::Sequence(vec![p])).collect()))
    }

    fn check(&self, plan: Plan) -> Result<CheckedPlan> {
        let positions = plan.positions()?;
        if !positions.keys().eq(&self.points) {
            return Err(invalid("plan does not cover exactly the domain"));
        }
        let mut observations: BTreeMap<Name, Observation> = BTreeMap::new();
        let spaces = self.problem.domain().spaces();
        let mut orders: Orders = spaces.map(|space| (space.name(), BTreeMap::new())).collect();
        for &(rule, ref pairs) in &self.rules {
            if rule.kind == Kind::Before {
                for pair in rule.pairs.pair_views() {
                    orders.entry(pair.source.name()).or_default().entry(rule.name).or_default();
                }
            }
            for (a, b) in pairs {
                let (x, y) = (positions[a], positions[b]);
                if rule.kind == Kind::Before {
                    let order = plan.compare(x, y);
                    if !order.is_lt() {
                        let tied = order.is_eq() && a != b;
                        let reason =
                            if tied { OrderFailure::Unordered } else { OrderFailure::Reversed };
                        let pair = (a.clone(), b.clone(), self.parameters.clone());
                        return Err(DependenceWitness::new(rule.name, pair).violation(reason));
                    }
                    let produced = orders.entry(a.space.name()).or_default();
                    produced.entry(rule.name).or_default().push((x.event, y.event));
                } else {
                    let gap = x.step.abs_diff(y.step);
                    if observations.get(&rule.name).is_none_or(|v| v.gap < gap) {
                        let pair = (a.clone(), b.clone());
                        observations.insert(rule.name, Observation { gap, pair });
                    }
                }
            }
        }
        Ok(CheckedPlan(Arc::new(Checked {
            plan,
            orders,
            positions,
            observations,
            parameters: self.parameters.clone(),
            limit: self.limit,
        })))
    }
}
