//! Inspect, edit, lower or save a checked schedule without another search.
pub(crate) mod rewrite;
use super::{Buffers, Problem, loops, memory_model};
use crate::{
    Point, Relation, Set, Values,
    analysis::storage::Times,
    diagnostics::DependenceWitness,
    errors::memory_error,
    figure, notebook, point,
    request::{detached, searching},
    values,
};
use engine as rs;
use pyo3::{
    exceptions::PyValueError,
    prelude::*,
    types::{PyDict, PyRange, PyType},
};
use std::collections::BTreeMap;

/// Consecutive levels at one path of a schedule.
#[pyclass(frozen, eq, module = "icosa")]
#[derive(PartialEq)]
pub(crate) struct Band(pub(super) rs::schedule::Band);

#[pymethods]
impl Band {
    fn __repr__(&self) -> String {
        let rs::schedule::Band { path, levels, permutable, coincident } = &self.0;
        let flag = |flag: bool| if flag { "True" } else { "False" };
        let coincident: Vec<_> = coincident.iter().copied().map(flag).collect();
        format!(
            "Band(path={path:?}, levels={}..{}, permutable={}, coincident=[{}])",
            levels.start,
            levels.end,
            flag(*permutable),
            coincident.join(", ")
        )
    }

    /// Child numbers from the root.
    #[getter]
    fn path(&self) -> Vec<usize> {
        self.0.path.clone()
    }

    /// The level numbers of the band.
    #[getter]
    fn levels<'py>(&self, py: Python<'py>) -> PyResult<Bound<'py, PyRange>> {
        let end = |level: usize| level.cast_signed();
        PyRange::new(py, end(self.0.levels.start), end(self.0.levels.end))
    }

    /// Whether every order of these levels satisfies the rules.
    #[getter]
    fn permutable(&self) -> bool {
        self.0.permutable
    }

    /// For each level, whether no required pair that ties on the levels before it advances on it.
    #[getter]
    fn coincident(&self) -> Vec<bool> {
        self.0.coincident.clone()
    }
}

fn split(input: &Bound<'_, PyAny>) -> PyResult<rs::schedule::Split> {
    match input.extract::<String>()?.as_str() {
        "ordered" => Ok(rs::schedule::Split::Ordered),
        "whole" => Ok(rs::schedule::Split::Whole),
        _ => Err(PyValueError::new_err("split must be \"ordered\" or \"whole\"")),
    }
}

/// A checked order of all instances of one problem.
#[pyclass(frozen, module = "icosa")]
pub(crate) struct Schedule(pub(crate) rs::Schedule);

#[pymethods]
impl Schedule {
    /// Instantiate the stored schedule and optionally show buffer reuse.
    #[pyo3(signature=(params=None, *, memory=None, sweep=None, limit=128, **named))]
    fn plot(
        &self,
        py: Python<'_>,
        params: Option<Values>,
        memory: Option<Buffers>,
        sweep: Option<figure::Sweep<'_>>,
        limit: usize,
        named: Option<&Bound<'_, PyDict>>,
    ) -> PyResult<figure::Figure> {
        let params = Problem(self.0.problem().clone()).bindings(params, named)?;
        let model = memory.map(|buffers| memory_model(buffers, None));
        figure::render(py, params, sweep, limit, |p| {
            let checked = self.0.instantiate(p, limit)?;
            figure::timeline(&checked, model.as_ref(), limit)
        })
    }

    pub(super) fn __repr__(&self) -> String {
        let spaces = self.0.problem().domain().spaces().len();
        let levels = self.0.times().entries().map(|entry| entry.tail()).max().unwrap_or(0);
        format!("Schedule(spaces={spaces}, levels={levels})")
    }

    fn _repr_html_(&self, py: Python<'_>) -> String {
        let nodes = py.detach(|| {
            notebook::attempt(|| self.0.lower(&rs::Values::new(), rs::schedule::Split::Ordered))
        });
        let body = nodes.map_or_else(
            || "Loop preview unavailable. Call loops() for details.".to_owned(),
            |nodes| loops::describe(&nodes),
        );
        notebook::schedule(&self.__repr__(), &body)
    }

    fn __reduce__<'py>(slf: &Bound<'py, Self>) -> PyResult<(Bound<'py, PyAny>, (String,))> {
        let text = slf.get().to_json(slf.py())?;
        Ok((slf.get_type().getattr("from_json")?, (text,)))
    }

    /// Check an injective schedule map. Its outputs become the levels of one band.
    #[staticmethod]
    fn from_map(py: Python<'_>, problem: &Problem, map: &Relation) -> PyResult<Self> {
        searching(py, || rs::Schedule::from_map(problem.0.clone(), &map.0)).map(Self)
    }

    /// The problem that the schedule orders.
    #[getter]
    fn problem(&self) -> Problem {
        Problem(self.0.problem().clone())
    }

    /// Every node of the schedule tree in pre-order.
    fn groups(&self, py: Python<'_>) -> PyResult<crate::inspection::Tuple> {
        rewrite::groups(py, &self.0)
    }

    /// Apply all changes, or none.
    fn rewrite(&self, py: Python<'_>, edits: Vec<rewrite::Rewrite>) -> PyResult<Self> {
        let edits: Vec<_> = edits.into_iter().map(|edit| edit.0).collect();
        searching(py, || self.0.rewrite(&edits)).map(Self)
    }

    /// The schedule of `problem` whose instances run when their images under `contraction` do.
    /// `order` ranks every statement of `problem` for ties.
    fn pullback(
        &self,
        py: Python<'_>,
        problem: &Problem,
        contraction: &Relation,
        order: Vec<String>,
    ) -> PyResult<Self> {
        let order: Vec<_> = order.iter().map(|name| rs::Name::text(name)).collect();
        searching(py, || self.0.pullback(problem.0.clone(), &contraction.0, &order)).map(Self)
    }

    /// Apply the edits in order and check the result once.
    fn edit(&self, py: Python<'_>, edits: Vec<Edit>) -> PyResult<Self> {
        let edits = edits.into_iter().map(|edit| edit.0).collect::<Vec<_>>();
        searching(py, || self.0.edit(&edits)).map(Self)
    }

    /// The child numbers from the root to the leaf that holds this statement.
    fn path(&self, statement: &str) -> PyResult<Vec<usize>> {
        self.0.path(rs::Name::text(statement)).map_err(crate::error)
    }

    /// Injective map from instances to the lexicographic times of one serial execution.
    fn map(&self, py: Python<'_>) -> PyResult<Relation> {
        detached(py, || self.0.map()).map(Relation)
    }

    /// All ordered pairs, or only those that the first `depth` levels order. Instances that may
    /// run in any order do not occur.
    #[pyo3(signature=(depth=None))]
    fn order(&self, py: Python<'_>, depth: Option<usize>) -> PyResult<Relation> {
        searching(py, || self.0.order(depth)).map(Relation)
    }

    /// The order alone, for donation and reuse proofs.
    #[getter]
    fn times(&self) -> Times {
        Times(self.0.times().clone())
    }

    /// Every band with the strongest flags that hold.
    fn bands(&self, py: Python<'_>) -> PyResult<Vec<Band>> {
        Ok(searching(py, || self.0.bands())?.into_iter().map(Band).collect())
    }

    /// Whether no required pair that ties on the levels before `level` advances on it.
    fn is_parallel(&self, py: Python<'_>, level: usize) -> PyResult<bool> {
        searching(py, || self.0.is_parallel(level))
    }

    /// One pair that keeps `level` serial, or None for a parallel level.
    fn carried_dependence(
        &self,
        py: Python<'_>,
        level: usize,
    ) -> PyResult<Option<DependenceWitness>> {
        searching(py, || self.0.carried_dependence(level)).map(|w| w.map(DependenceWitness))
    }

    /// Prove strict order for every pair. Both endpoints must lie in the domain.
    fn guarantees(&self, py: Python<'_>, pairs: &Relation) -> PyResult<bool> {
        searching(py, || self.0.guarantees(&pairs.0))
    }

    /// Check the occupied steps and named observations at one parameter assignment.
    #[pyo3(signature=(params=None, *, limit=10_000, **named))]
    fn instantiate(
        &self,
        py: Python<'_>,
        params: Option<Values>,
        limit: usize,
        named: Option<&Bound<'_, PyDict>>,
    ) -> PyResult<CheckedPlan> {
        let fixed = Problem(self.0.problem().clone()).bindings(params, named)?;
        searching(py, || self.0.instantiate(&fixed, limit)).map(CheckedPlan)
    }

    /// Render the checked loops as pseudocode with inclusive bounds.
    /// t indexes time, x indexes a statement, q denotes a floor and $ marks a parameter.
    /// split="ordered" cuts the outer loop where the active statements change. split="whole"
    /// keeps one loop per level.
    #[pyo3(signature=(*, known=None, split=rs::schedule::Split::Ordered), text_signature="($self, *, known=None, split='ordered')")]
    fn loops(
        &self,
        py: Python<'_>,
        known: Option<Values>,
        #[pyo3(from_py_with = split)] split: rs::schedule::Split,
    ) -> PyResult<String> {
        let known = values(known);
        searching(py, || self.0.lower(&known, split)).map(|nodes| loops::describe(&nodes))
    }

    /// The same loops as `loops` in immutable instructions.
    #[pyo3(signature=(*, known=None, split=rs::schedule::Split::Ordered), text_signature="($self, *, known=None, split='ordered')")]
    fn loop_tree(
        &self,
        py: Python<'_>,
        known: Option<Values>,
        #[pyo3(from_py_with = split)] split: rs::schedule::Split,
    ) -> PyResult<crate::inspection::Tuple> {
        let known = values(known);
        let nodes = searching(py, || self.0.lower(&known, split))?;
        loops::tree(py, &nodes)
    }

    /// Generate Rust source from the same loops.
    #[pyo3(signature=(*, known=None, split=rs::schedule::Split::Ordered), text_signature="($self, *, known=None, split='ordered')")]
    fn rust(
        &self,
        py: Python<'_>,
        known: Option<Values>,
        #[pyo3(from_py_with = split)] split: rs::schedule::Split,
    ) -> PyResult<String> {
        let known = values(known);
        searching(py, || rs::schedule::rust(&self.0.lower(&known, split)?))
    }

    /// The problem, every level and the notes as JSON text.
    fn to_json(&self, py: Python<'_>) -> PyResult<String> {
        detached(py, || self.0.to_json())
    }

    /// Read JSON text and check the schedule against its rules again.
    #[classmethod]
    fn from_json(_cls: &Bound<'_, PyType>, py: Python<'_>, source: &str) -> PyResult<Self> {
        searching(py, || rs::Schedule::from_json(source)).map(Self)
    }
}

/// One change of a schedule. A path lists child numbers from the root and defaults to it.
#[pyclass(frozen, from_py_object, module = "icosa")]
#[derive(Clone)]
pub(crate) struct Edit(pub(super) rs::Edit);

#[pymethods]
impl Edit {
    fn __repr__(&self) -> String {
        let text = format!("{:?}", self.0);
        let kind = text.split(' ').next().unwrap_or_default();
        format!("Edit({kind})")
    }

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
    /// Group steps of the outer levels into tiles of these sizes.
    #[staticmethod]
    #[pyo3(signature=(sizes, *, path=None))]
    fn tile(sizes: Vec<u32>, path: Option<Vec<usize>>) -> Self {
        Self(rs::Edit::Tile { path: path.unwrap_or_default(), sizes })
    }
    /// Swap two levels.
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
    /// Name the node at a path.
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
    /// Plot the execution groups in order.
    #[pyo3(signature=(*, limit=128))]
    fn plot(&self, py: Python<'_>, limit: usize) -> PyResult<figure::Figure> {
        figure::render(py, rs::Values::new(), None, limit, |_| icosa_plot::plan(&self.0, limit))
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
        let plan = searching(py, || Ok(model.measure(&self.0)))?;
        plan.map(MemoryPlan).map_err(memory_error)
    }

    /// Check order only at this plan's parameter assignment.
    fn guarantees(&self, py: Python<'_>, pairs: &Relation) -> PyResult<bool> {
        searching(py, || self.0.guarantees(&pairs.0))
    }
}

/// The greatest gap of one preference in a finite execution.
#[pyclass(frozen, module = "icosa")]
pub(crate) struct Observation(rs::schedule::Observation);

#[pymethods]
impl Observation {
    fn __repr__(&self) -> String {
        let (before, after) = &self.0.pair;
        format!("Observation(gap={}, {before} → {after})", self.gap())
    }

    /// The greatest gap in occupied steps.
    #[getter]
    fn gap(&self) -> usize {
        self.0.gap
    }

    /// A pair with this gap.
    #[getter]
    fn pair(&self) -> (Point, Point) {
        (point(&self.0.pair.0), point(&self.0.pair.1))
    }
}

/// A finite execution with a reusable slot for each output.
#[pyclass(frozen, module = "icosa")]
pub(crate) struct MemoryPlan(pub(crate) planning::memory::MemoryPlan);

#[pymethods]
impl MemoryPlan {
    /// Plot the lifetime of each value in its slot.
    #[pyo3(signature=(*, limit=128))]
    fn plot(&self, py: Python<'_>, limit: usize) -> PyResult<figure::Figure> {
        figure::render(py, rs::Values::new(), None, limit, |_| icosa_plot::memory(&self.0, limit))
    }

    fn __repr__(&self) -> String {
        format!(
            "MemoryPlan(peak_bytes={}, reserved_bytes={})",
            self.peak_bytes(),
            self.reserved_bytes()
        )
    }

    /// The most live bytes at one time.
    #[getter]
    fn peak_bytes(&self) -> u128 {
        self.0.peak_bytes()
    }
    /// The total capacity of all slots.
    #[getter]
    fn reserved_bytes(&self) -> u128 {
        self.0.reserved_bytes()
    }
    /// The capacity of each slot in bytes.
    #[getter]
    fn capacities(&self) -> Vec<u64> {
        self.0.capacities().to_vec()
    }

    /// (point, first group, last group, bytes) of each output. Both groups are inclusive.
    fn live_ranges(&self) -> Vec<(Point, usize, usize, u64)> {
        let ranges = self.0.live_ranges();
        ranges.map(|(output, range)| (point(output), range.start, range.end, range.bytes)).collect()
    }

    /// Sequential steps with an optional output slot for each event.
    #[getter]
    fn steps(&self) -> Vec<Vec<(Point, Option<usize>)>> {
        let slot = |p: &rs::Point| (point(p), self.0.assignments().get(p).copied());
        let steps = &self.0.checked().plan().0;
        steps.iter().map(|s| s.points().iter().map(slot).collect()).collect()
    }
}
