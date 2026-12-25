//! The enumerated inputs of finite measurements, resolved once for all schedules.
use super::{Machine, Objectives};
use crate::runtime::Traversal;
use crate::schedule::memory::Memory;
use crate::schedule::retention::{
    Model, PreparedStorage,
    replay::{Events, Occupancy, Span},
};
use crate::{Point, Problem, Relation, Result, Rule, Values, invalid};

/// One parameter binding of a problem. Instances are indices into `points`.
pub(super) struct Binding {
    pub(super) parameters: Values,
    /// All instances in point order.
    pub(super) points: Vec<Point>,
    /// The instance pairs of each requested rule.
    pub(super) pairs: Vec<Vec<(usize, usize)>>,
    pub(super) storage: Option<Placed>,
    /// The outputs of a slot model.
    pub(super) slots: Option<Placed>,
}

/// Storage with the instance of each of its events.
pub(super) struct Placed {
    events: Events,
    instances: Vec<usize>,
}

impl Placed {
    fn new(events: Events, points: &[Point]) -> Result<Self> {
        let instances = events.locate(|p| -> Result<_> { Ok(find(points, p)) })?;
        Ok(Self { events, instances })
    }

    /// Live storage when each instance occupies `span`.
    pub(super) fn occupy<T: Copy + Ord>(
        &self,
        span: impl Fn(usize) -> Span<T>,
    ) -> Result<Occupancy<'_, T>> {
        self.events.occupy(self.instances.iter().map(|&i| span(i)).collect())
    }

    /// The storage with the position of each of its events.
    pub(super) fn at(&self, positions: &[usize]) -> (&Events, Vec<usize>) {
        (&self.events, self.instances.iter().map(|&i| positions[i]).collect())
    }
}

impl Binding {
    /// The limit applies to the bindings and, in each binding, to the
    /// instances, to the pairs of all rules together and to each storage
    /// enumeration. The storage events must lie in the problem domain.
    pub(super) fn enumerate(
        model: &Objectives,
        problem: &Problem,
        rules: &[&Rule],
        limit: usize,
    ) -> Result<Vec<Self>> {
        let storage = model.storage.as_ref().map(PreparedStorage::model);
        let context = &model.context;
        let params = problem.rules().iter().flat_map(|r| r.pairs().parameters());
        let stored = storage.into_iter().flat_map(Model::parameters);
        let mut required = problem.domain().parameters().iter().chain(params).chain(stored);
        if let Some(p) = required.find(|p| !context.parameters().contains(p)) {
            return Err(invalid(format!("missing execution parameter {p}")));
        }
        let memory = match &model.machine {
            Machine::Serial { slots, .. } => slots.as_ref(),
            Machine::Symbolic | Machine::Timed { .. } => None,
        };
        let bindings = context.bindings(limit)?;
        if bindings.is_empty() {
            return Err(invalid("empty execution context"));
        }
        let bind = |parameters| Self::new(problem, rules, (storage, memory), parameters, limit);
        bindings.into_iter().map(bind).collect()
    }

    fn new(
        problem: &Problem,
        rules: &[&Rule],
        (storage, memory): (Option<&Model>, Option<&Memory>),
        parameters: Values,
        limit: usize,
    ) -> Result<Self> {
        let points = problem.domain().points(&parameters, limit)?;
        let mut remaining = limit;
        let mut pairs = Vec::with_capacity(rules.len());
        for rule in rules {
            let links = rule.pairs().pairs(&parameters, remaining)?;
            remaining -= links.len();
            Traversal::default().add(links.len())?;
            pairs.push(links.iter().map(|(a, b)| (find(&points, a), find(&points, b))).collect());
        }
        let stored = |model: &Model| Placed::new(Events::new(model, &parameters, limit)?, &points);
        let storage = storage.map(stored).transpose()?;
        let slots = |memory: &Memory| {
            let baseline = problem.linearize(&parameters, limit)?;
            Placed::new(memory.values(&baseline)?, &points)
        };
        let slots = memory.map(slots).transpose()?;
        Ok(Self { parameters, points, pairs, storage, slots })
    }

    /// All instances in the order of `map`, with their times.
    pub(super) fn execution(
        &self,
        map: &Relation,
        limit: usize,
    ) -> Result<(Vec<Point>, Vec<Point>)> {
        let mut list = map.pairs(&self.parameters, limit)?;
        list.sort_unstable_by(|(_, x), (_, y)| x.coordinates.cmp(&y.coordinates));
        Ok(list.into_iter().unzip())
    }

    /// The position of each instance in an order of all instances.
    pub(super) fn positions(&self, order: &[Point]) -> Result<Vec<usize>> {
        Traversal::default().add(order.len())?;
        let mut positions = vec![0; self.points.len()];
        for (position, point) in order.iter().enumerate() {
            positions[find(&self.points, point)] = position;
        }
        Ok(positions)
    }
}

fn find(points: &[Point], point: &Point) -> usize {
    points.binary_search(point).expect("rules, storage and schedules are scoped to the domain")
}
