//! Inspect, edit, lower or save a checked schedule without another search.
pub(crate) mod rewrite;
use super::{Buffers, Problem, loops, memory_model};
use crate::{
    Point, Relation, Set, Values, analysis::storage::Times, detached, notebook, plot, point, values,
};
use engine as rs;
use pyo3::{exceptions::PyValueError, prelude::*};
use std::collections::BTreeMap;

type Bands = (Vec<usize>, Vec<bool>);

/// The first level of each band and a parallel flag per level, or None for a shared clock
/// or a split schedule.
pub(super) fn bands(schedule: &rs::Schedule) -> rs::Result<Option<Bands>> {
    let split = schedule.times().entries().any(|entry| !entry.branches().is_empty());
    if split || schedule.clock().is_some() {
        return Ok(None);
    }
    let bands = &schedule.notes().bands;
    let levels = 0..bands.last().map_or(0, |band| band.levels.end);
    let parallel = levels.map(|level| schedule.is_parallel(level)).collect::<rs::Result<_>>()?;
    Ok(Some((bands.iter().map(|band| band.levels.start).collect(), parallel)))
}

fn split(input: &Bound<'_, PyAny>) -> PyResult<rs::Split> {
    match input.extract::<String>()?.as_str() {
        "ordered" => Ok(rs::Split::Ordered),
        "whole" => Ok(rs::Split::Whole),
        _ => Err(PyValueError::new_err("split must be \"ordered\" or \"whole\"")),
    }
}

/// A checked order of all instances of one problem.
#[pyclass(frozen, module = "icosa")]
pub(crate) struct Schedule(pub(crate) rs::Schedule);

#[pymethods]
impl Schedule {
    /// Instantiate the stored schedule and optionally show buffer reuse.
    #[pyo3(signature=(params=None, *, memory=None, sweep=None, limit=128))]
    fn plot(
        &self,
        py: Python<'_>,
        params: Option<Values>,
        memory: Option<Buffers>,
        sweep: Option<plot::Sweep<'_>>,
        limit: usize,
    ) -> PyResult<plot::Figure> {
        let model = memory.map(|buffers| memory_model(buffers, None));
        plot::render(py, params, sweep, limit, |p| {
            let checked = self.0.instantiate(p, limit)?;
            plot::timeline(&checked, model.as_ref(), limit)
        })
    }

    fn __repr__(&self) -> String {
        let spaces = self.0.problem().domain().spaces().len();
        let levels = self.0.times().entries().map(|entry| entry.tail()).max().unwrap_or(0);
        format!("Schedule(spaces={spaces}, levels={levels})")
    }

    fn _repr_html_(&self, py: Python<'_>) -> String {
        let nodes = py
            .detach(|| notebook::attempt(|| self.0.lower(&rs::Values::new(), rs::Split::Ordered)));
        let body = nodes.map_or_else(
            || "Loop preview unavailable. Call loops() for details.".to_owned(),
            |nodes| loops::describe(&nodes),
        );
        notebook::schedule(&self.__repr__(), &body)
    }

    /// Check an injective schedule map. Its outputs become the levels of one band.
    #[staticmethod]
    fn from_map(py: Python<'_>, problem: &Problem, schedule_map: &Relation) -> PyResult<Self> {
        detached(py, || rs::Schedule::from_map(problem.0.clone(), &schedule_map.0)).map(Self)
    }

    fn groups(&self, py: Python<'_>) -> PyResult<crate::inspection::Tuple> {
        rewrite::groups(py, &self.0)
    }
    fn bind_effects(&self, py: Python<'_>, effects: &super::Dependences) -> PyResult<Self> {
        detached(py, || self.0.bind_effects(&effects.0)).map(Self)
    }
    #[getter]
    fn has_effects(&self) -> bool {
        self.0.has_effects()
    }
    fn rewrite(&self, py: Python<'_>, edits: Vec<Py<rewrite::Rewrite>>) -> PyResult<Self> {
        detached(py, || {
            self.0.rewrite(&edits.iter().map(|e| e.get().0.clone()).collect::<Vec<_>>())
        })
        .map(Self)
    }
    /// Apply the edits in order and check the result once.
    fn edit(&self, py: Python<'_>, edits: Vec<Edit>) -> PyResult<Self> {
        let edits = edits.into_iter().map(|edit| edit.0).collect::<Vec<_>>();
        detached(py, || self.0.edit(&edits)).map(Self)
    }

    /// The child numbers from the root to the leaf that holds this statement.
    fn path(&self, statement: &str) -> PyResult<Vec<usize>> {
        self.0.path(rs::Name::text(statement)).map_err(crate::error)
    }

    /// Injective map from instances to the lexicographic times of one serial execution.
    #[getter]
    fn schedule_map(&self, py: Python<'_>) -> PyResult<Relation> {
        detached(py, || self.0.map()).map(Relation)
    }

    /// All ordered pairs. Instances that may run in any order do not occur.
    fn order(&self, py: Python<'_>) -> PyResult<Relation> {
        detached(py, || self.0.order(None)).map(Relation)
    }

    /// The order alone, for donation and reuse proofs.
    #[getter]
    fn times(&self) -> Times {
        Times(self.0.times().clone())
    }

    /// Band starts and parallel flags per level, or None for shared clocks and split schedules.
    #[getter]
    fn bands(&self, py: Python<'_>) -> PyResult<Option<Bands>> {
        detached(py, || bands(&self.0))
    }

    /// Parallel flags in level order, or None for shared clocks and split schedules.
    #[getter]
    fn parallel(&self, py: Python<'_>) -> PyResult<Option<Vec<bool>>> {
        Ok(self.bands(py)?.map(|(_, flags)| flags))
    }

    /// Prove strict order for every pair. Both endpoints must lie in the domain.
    fn guarantees(&self, py: Python<'_>, pairs: &Relation) -> PyResult<bool> {
        detached(py, || self.0.guarantees(&pairs.0))
    }

    /// Check the occupied steps and named observations at one parameter assignment.
    #[pyo3(signature=(params=None, *, limit=10_000))]
    fn instantiate(
        &self,
        py: Python<'_>,
        params: Option<Values>,
        limit: usize,
    ) -> PyResult<CheckedPlan> {
        detached(py, || self.0.instantiate(&values(params), limit)).map(CheckedPlan)
    }

    /// Render the checked loops as pseudocode with inclusive bounds.
    /// t indexes time, x indexes a statement, q denotes a floor and $ marks a parameter.
    /// split="ordered" cuts the outer loop where the active statements change. split="whole"
    /// keeps one loop per level.
    #[pyo3(signature=(*, known=None, split=rs::Split::Ordered))]
    fn loops(
        &self,
        py: Python<'_>,
        known: Option<Values>,
        #[pyo3(from_py_with = split)] split: rs::Split,
    ) -> PyResult<String> {
        detached(py, || self.0.lower(&values(known), split)).map(|nodes| loops::describe(&nodes))
    }

    #[pyo3(signature=(*, known=None, split=rs::Split::Ordered))]
    fn loop_tree(
        &self,
        py: Python<'_>,
        known: Option<Values>,
        #[pyo3(from_py_with = split)] split: rs::Split,
    ) -> PyResult<crate::inspection::Tuple> {
        let nodes = detached(py, || self.0.lower(&values(known), split))?;
        loops::tree(py, &nodes)
    }

    /// Generate Rust source from the same loops.
    #[pyo3(signature=(*, known=None, split=rs::Split::Ordered))]
    fn rust(
        &self,
        py: Python<'_>,
        known: Option<Values>,
        #[pyo3(from_py_with = split)] split: rs::Split,
    ) -> PyResult<String> {
        detached(py, || rs::schedule::rust(&self.0.lower(&values(known), split)?))
    }

    /// The problem, every level and the notes as JSON text.
    fn json(&self, py: Python<'_>) -> PyResult<String> {
        detached(py, || self.0.to_json())
    }

    /// Read JSON text and check the schedule against its rules again.
    #[staticmethod]
    fn parse(py: Python<'_>, source: &str) -> PyResult<Self> {
        detached(py, || rs::Schedule::from_json(source)).map(Self)
    }
}

/// One change of a schedule. A path lists child numbers from the root and defaults to it.
#[pyclass(frozen, from_py_object, module = "icosa")]
#[derive(Clone)]
pub(crate) struct Edit(pub(super) rs::Edit);

#[pymethods]
impl Edit {
    /// Run each filter as a child of its own, after the first `depth` levels.
    #[staticmethod]
    #[pyo3(signature=(filters, *, depth=0, unordered=false, path=None))]
    fn split(
        filters: Vec<Bound<'_, Set>>,
        depth: usize,
        unordered: bool,
        path: Option<Vec<usize>>,
    ) -> Self {
        let filters = filters.iter().map(|s| s.get().0.clone()).collect();
        Self(rs::Edit::Split { path: path.unwrap_or_default(), depth, filters, unordered })
    }
    #[staticmethod]
    #[pyo3(signature=(sizes, *, path=None))]
    fn tile(sizes: Vec<u32>, path: Option<Vec<usize>>) -> Self {
        Self(rs::Edit::Tile { path: path.unwrap_or_default(), sizes })
    }
    #[staticmethod]
    #[pyo3(signature=(a, b, *, path=None))]
    fn interchange(a: usize, b: usize, path: Option<Vec<usize>>) -> Self {
        Self(rs::Edit::Interchange { path: path.unwrap_or_default(), a, b })
    }
    /// Group `size` steps of one level for these statements of an unsplit schedule.
    #[staticmethod]
    fn strip(statements: Vec<String>, level: usize, size: u32) -> Self {
        let statements = statements.iter().map(|name| rs::Name::text(name)).collect();
        Self(rs::Edit::Strip { statements, level, size })
    }
    #[staticmethod]
    #[pyo3(signature=(name, *, path=None))]
    fn mark(name: String, path: Option<Vec<usize>>) -> Self {
        Self(rs::Edit::Mark { path: path.unwrap_or_default(), name })
    }
}

/// A finite execution, grouped by occupied outer step.
#[pyclass(frozen, module = "icosa")]
pub(crate) struct CheckedPlan(pub(crate) rs::schedule::CheckedPlan);

#[pymethods]
impl CheckedPlan {
    #[pyo3(signature=(*, limit=128))]
    fn plot(&self, py: Python<'_>, limit: usize) -> PyResult<plot::Figure> {
        plot::render(py, None, None, limit, |_| icosa_plot::plan(&self.0, limit))
    }

    fn __repr__(&self) -> String {
        format!(
            "CheckedPlan(steps={}, observations={})",
            self.0.plan().0.len(),
            self.0.observations().len()
        )
    }

    /// Events within a step are in execution order.
    #[getter]
    fn steps(&self) -> Vec<Vec<Point>> {
        self.0.plan().0.iter().map(|s| s.points().iter().map(point).collect()).collect()
    }

    /// Largest gap and a witnessing pair for each nonempty preference on the problem.
    #[getter]
    fn observations(&self) -> BTreeMap<String, Observation> {
        self.0
            .observations()
            .iter()
            .map(|(name, obs)| (name.to_string(), Observation(obs.clone())))
            .collect()
    }

    /// Assign buffers without changing the execution or its parameter values.
    #[pyo3(signature=(buffers, *, budget_bytes=None))]
    fn memory(
        &self,
        py: Python<'_>,
        buffers: Buffers,
        budget_bytes: Option<u128>,
    ) -> PyResult<MemoryPlan> {
        let model = memory_model(buffers, budget_bytes);
        detached(py, || model.measure(&self.0)).map(MemoryPlan)
    }

    /// Check order only at this plan's parameter assignment.
    fn guarantees(&self, py: Python<'_>, pairs: &Relation) -> PyResult<bool> {
        detached(py, || self.0.guarantees(&pairs.0))
    }
}

#[pyclass(frozen, module = "icosa")]
pub(crate) struct Observation(rs::schedule::Observation);

#[pymethods]
impl Observation {
    fn __repr__(&self) -> String {
        let (before, after) = &self.0.pair;
        format!("Observation(gap={}, {before} → {after})", self.gap())
    }

    #[getter]
    fn gap(&self) -> usize {
        self.0.gap
    }

    #[getter]
    fn pair(&self) -> (Point, Point) {
        (point(&self.0.pair.0), point(&self.0.pair.1))
    }
}

#[pyclass(frozen, module = "icosa")]
pub(crate) struct MemoryPlan(pub(crate) rs::schedule::memory::MemoryPlan);

#[pymethods]
impl MemoryPlan {
    #[pyo3(signature=(*, limit=128))]
    fn plot(&self, py: Python<'_>, limit: usize) -> PyResult<plot::Figure> {
        plot::render(py, None, None, limit, |_| icosa_plot::memory(&self.0, limit))
    }

    fn __repr__(&self) -> String {
        format!(
            "MemoryPlan(peak_bytes={}, reserved_bytes={})",
            self.peak_bytes(),
            self.reserved_bytes()
        )
    }

    #[getter]
    fn peak_bytes(&self) -> u128 {
        self.0.peak_bytes()
    }
    #[getter]
    fn reserved_bytes(&self) -> u128 {
        self.0.reserved_bytes()
    }
    #[getter]
    fn capacities(&self) -> Vec<u64> {
        self.0.capacities().to_vec()
    }
    /// Sequential steps with an optional output slot for each event.
    #[getter]
    fn steps(&self) -> Vec<Vec<(Point, Option<usize>)>> {
        let slot = |p: &rs::Point| (point(p), self.0.assignments().get(p).copied());
        let steps = &self.0.checked().plan().0;
        steps.iter().map(|s| s.points().iter().map(slot).collect()).collect()
    }
}
