//! The enumerated inputs of concrete measurements, resolved once for all clocks.
use crate::runtime::Traversal;
use crate::schedule::retention::{Model, replay::Events};
use crate::{Point, Problem, Result, Rule, Values, invalid};

/// One parameter binding of a problem. Instances are indices into `points`.
pub(in crate::schedule::execution) struct Binding {
    pub(in crate::schedule::execution) costs: Vec<u64>,
    pub(in crate::schedule::execution) slots: Option<(crate::schedule::memory::Graph, Vec<usize>)>,
    pub(in crate::schedule::execution) parameters: Values,
    /// All instances in point order.
    pub(in crate::schedule::execution) points: Vec<Point>,
    /// The instance pairs of each requested rule.
    pub(in crate::schedule::execution) pairs: Vec<Vec<(usize, usize)>>,
    pub(in crate::schedule::execution) storage: Option<Events>,
    /// The instance of each storage event.
    pub(in crate::schedule::execution) events: Vec<usize>,
}

impl Binding {
    /// The limit applies to the bindings and, in each binding, to the
    /// instances, to the pairs of all rules together and to each storage
    /// enumeration. The storage events must lie in the problem domain.
    pub(in crate::schedule::execution) fn enumerate(
        model: &super::Objectives,
        problem: &Problem,
        rules: &[&Rule],
        space: &mut crate::runtime::Workspace,
    ) -> Result<Vec<Self>> {
        let storage = model.layout.storage();
        let (context, limit) = (&model.context, model.limit);
        if let Some(name) = model.costs.keys().find(|&&n| !problem.has_statement(n)) {
            return Err(invalid(format!("unknown statement {name}")));
        }
        let params = problem.rules().iter().flat_map(|r| r.pairs().parameters());
        let stored = storage.into_iter().flat_map(Model::parameters);
        let mut required = problem.domain().parameters().iter().chain(params).chain(stored);
        if let Some(p) = required.find(|p| !context.parameters().contains(p)) {
            return Err(invalid(format!("missing execution parameter {p}")));
        }
        let bindings = context.bindings(limit)?;
        if bindings.is_empty() {
            return Err(invalid("empty execution context"));
        }
        space.include::<Self>(bindings.len())?;
        let bind = |parameters: Values| -> Result<Self> {
            space.include::<Vec<(usize, usize)>>(rules.len())?;
            let points = problem.domain().points(&parameters, limit)?;
            space.include::<Point>(points.len())?;
            let mut traversal = Traversal::default();
            traversal.add(points.len())?;
            let pair = |(a, b): &(Point, Point)| (find(&points, a), find(&points, b));
            let mut remaining = limit;
            let mut pairs = Vec::with_capacity(rules.len());
            for rule in rules {
                let links = rule.take_pairs(&parameters, &mut remaining)?;
                space.include::<(usize, usize)>(links.len())?;
                traversal.add(links.len())?;
                pairs.push(links.iter().map(pair).collect());
            }
            let storage = storage.map(|m| Events::new(m, &parameters, limit)).transpose()?;
            let events = match &storage {
                Some(storage) => storage.locate(|p| -> Result<_> { Ok(find(&points, p)) })?,
                None => Vec::new(),
            };
            space.include::<usize>(events.len())?;
            let costs = if matches!(model.machine, super::Machine::Serial) {
                space.include::<u64>(points.len())?;
                points
                    .iter()
                    .map(|p| model.costs.get(&p.space.name()).copied().unwrap_or(1))
                    .collect()
            } else {
                Vec::new()
            };
            let slots = if let super::Layout::Slots(memory) = &model.layout {
                space.include::<usize>(points.len())?;
                let graph = memory.prepare(problem, &parameters, limit)?;
                let nodes = points.iter().map(|p| graph.node(p)).collect();
                Some((graph, nodes))
            } else {
                None
            };
            Ok(Self { costs, slots, parameters, points, pairs, storage, events })
        };
        bindings.into_iter().map(bind).collect()
    }

    /// The position of each instance in an order of all instances.
    pub(in crate::schedule::execution) fn positions(&self, order: &[Point]) -> Result<Vec<usize>> {
        Traversal::default().add(order.len())?;
        let mut positions = vec![0; self.points.len()];
        for (position, point) in order.iter().enumerate() {
            positions[find(&self.points, point)] = position;
        }
        Ok(positions)
    }

    /// The storage with the position of each of its events.
    pub(in crate::schedule::execution) fn placed(
        &self,
        positions: &[usize],
    ) -> Option<(&Events, Vec<usize>)> {
        let events = self.storage.as_ref()?;
        Some((events, self.events.iter().map(|&i| positions[i]).collect()))
    }
}

fn find(points: &[Point], point: &Point) -> usize {
    points.binary_search(point).expect("rules, storage and clocks are scoped to the domain")
}
