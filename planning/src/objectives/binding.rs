//! The enumerated inputs of finite measurements, resolved once for all schedules.
use super::{Machine, Objectives};
use crate::memory::Memory;
use crate::replay::{Events, Occupancy, Span};
use crate::retention::{Model, PreparedStorage};
use crate::{invalid, region, traverse};
use icosa::runtime::Workspace;
use icosa::{Name, Point, Problem, Result, Rule, Set, Values};
use std::collections::BTreeSet;

/// One parameter binding of a problem. Instances are indices into `points`.
pub(super) struct Binding {
    /// Bounds each enumeration.
    pub(super) limit: usize,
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
    fn new(events: Events, points: &[Point], space: &mut Workspace) -> Result<Self> {
        let instances = events.locate(|p| -> Result<_> { Ok(find(points, p)) })?;
        space.include::<usize>(instances.len())?;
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
    /// enumeration. The storage events must lie in the problem domain. `parameters` are those
    /// of the domain and the rules, and `space` accounts for the result.
    pub(super) fn enumerate(
        model: &Objectives,
        problem: &Problem,
        rules: &[&Rule],
        parameters: &BTreeSet<Name>,
        limit: usize,
        space: &mut Workspace,
    ) -> Result<Vec<Self>> {
        let storage = model.storage.as_ref().map(PreparedStorage::model);
        let context = &model.context;
        let mut required = parameters.iter().chain(storage.into_iter().flat_map(Model::parameters));
        if let Some(p) = required.find(|p| !context.parameters().contains(p)) {
            return Err(invalid(format!("missing execution parameter {p}")));
        }
        let memory = match &model.machine {
            Machine::Serial { slots, .. } => slots.as_ref(),
            Machine::Symbolic | Machine::Timed { .. } => None,
        };
        let bindings = bindings(context, limit)?;
        if bindings.is_empty() {
            return Err(invalid("empty execution context"));
        }
        space.include::<Self>(bindings.len())?;
        let bind =
            |parameters| Self::new(problem, rules, (storage, memory), parameters, limit, space);
        bindings.into_iter().map(bind).collect()
    }

    fn new(
        problem: &Problem,
        rules: &[&Rule],
        (storage, memory): (Option<&Model>, Option<&Memory>),
        parameters: Values,
        limit: usize,
        space: &mut Workspace,
    ) -> Result<Self> {
        space.include::<Vec<(usize, usize)>>(rules.len())?;
        let points = problem.domain().points(&parameters, limit)?;
        space.include::<Point>(points.len())?;
        let mut remaining = limit;
        let mut pairs = Vec::with_capacity(rules.len());
        for rule in rules {
            let links = rule.pairs().pairs(&parameters, remaining)?;
            remaining -= links.len();
            space.include::<(usize, usize)>(links.len())?;
            traverse(links.len())?;
            pairs.push(links.iter().map(|(a, b)| (find(&points, a), find(&points, b))).collect());
        }
        let storage = match storage {
            Some(model) => {
                Some(Placed::new(Events::new(model, &parameters, limit)?, &points, space)?)
            }
            None => None,
        };
        let slots = match memory {
            Some(memory) => {
                let baseline = problem.linearize(&parameters, limit)?;
                Some(Placed::new(memory.values(&baseline)?, &points, space)?)
            }
            None => None,
        };
        Ok(Self { limit, parameters, points, pairs, storage, slots })
    }

    /// The position of each instance in an order of all instances.
    pub(super) fn positions(&self, order: &[Point]) -> Result<Vec<usize>> {
        traverse(order.len())?;
        let mut positions = vec![0; self.points.len()];
        for (position, point) in order.iter().enumerate() {
            positions[find(&self.points, point)] = position;
        }
        Ok(positions)
    }
}

/// Every parameter value of a bounded context.
fn bindings(context: &Set, limit: usize) -> Result<Vec<Values>> {
    let names = context.parameters();
    let values = region(context)?.by_parameters(names)?.domain()?;
    let points = values.points(&Values::new(), limit)?.into_iter();
    Ok(points.map(|point| names.iter().copied().zip(point.coordinates).collect()).collect())
}

pub(super) fn find(points: &[Point], point: &Point) -> usize {
    points.binary_search(point).expect("rules, storage and schedules are scoped to the domain")
}
