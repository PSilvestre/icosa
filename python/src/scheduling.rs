//! Problems with named rules, and the queries and solvers that take one.
use super::{
    Int, Relation, Set, Values, bindings, builder, declared,
    diagnostics::Conflict,
    error,
    errors::memory_error,
    event,
    figure::{self, Figure},
    request::{Request, detached, evidence, interruptible, searching},
};
pub(super) mod access;
pub(super) mod bound;
pub(super) mod cycle;
pub(super) mod loops;
pub(super) mod result;
pub(super) mod shape;
pub(super) mod solver;
use cycle::CycleAnalysis;
use engine as rs;
use planning::{memory::Memory, objectives::RankingFile};
use pyo3::{
    exceptions::{PyTypeError, PyValueError},
    prelude::*,
    types::{PyDict, PyType},
};
use result::{CheckedPlan, MemoryPlan, Schedule};
use rs::schedule::{Plan, Step};
use std::collections::BTreeMap;

/// Named pairs of instances with a required order or a preference.
#[pyclass(frozen, from_py_object, module = "icosa")]
#[derive(Clone)]
pub(super) struct Rule(rs::Rule);

#[pymethods]
impl Rule {
    fn __repr__(&self) -> String {
        format!("Rule.{}({:?}, {:#})", self.kind(), self.name(), self.0.pairs())
    }

    fn __eq__(&self, py: Python<'_>, other: &Self) -> PyResult<bool> {
        let (a, b) = (&self.0, &other.0);
        detached(py, || {
            Ok(a.name() == b.name() && a.kind() == b.kind() && a.pairs().is_equal(b.pairs())?)
        })
    }

    fn __reduce__<'py>(
        slf: &Bound<'py, Self>,
    ) -> PyResult<(Bound<'py, PyAny>, (String, Relation))> {
        let rule = slf.get();
        Ok((slf.get_type().getattr(rule.kind())?, (rule.name(), rule.pairs())))
    }

    /// Each source must run strictly before its target.
    #[classmethod]
    fn before(_cls: &Bound<'_, PyType>, name: &str, pairs: &Relation) -> Self {
        Self(rs::Rule::before(name, pairs.0.clone()))
    }

    /// Prefer equal steps for both ends.
    #[classmethod]
    fn align(_cls: &Bound<'_, PyType>, name: &str, pairs: &Relation) -> Self {
        Self(rs::Rule::align(name, pairs.0.clone()))
    }

    /// Prefer a short gap between both ends.
    #[classmethod]
    fn near(_cls: &Bound<'_, PyType>, name: &str, pairs: &Relation) -> Self {
        Self(rs::Rule::near(name, pairs.0.clone()))
    }

    /// The name of the rule, unique within a problem.
    #[getter]
    fn name(&self) -> String {
        self.0.name().to_string()
    }

    /// "before", "align" or "near".
    #[getter]
    fn kind(&self) -> &'static str {
        match self.0.kind() {
            rs::schedule::Kind::Before => "before",
            rs::schedule::Kind::Align => "align",
            rs::schedule::Kind::Near => "near",
        }
    }

    /// The pairs from source to target.
    #[getter]
    fn pairs(&self) -> Relation {
        Relation(self.0.pairs().clone())
    }
}

#[derive(FromPyObject)]
enum Rules<'py> {
    Dependencies(Bound<'py, Relation>),
    Named(Vec<Rule>),
}

#[derive(FromPyObject)]
enum Order {
    Checked(Py<Schedule>),
    Map(Py<Relation>),
}

pub(crate) type Buffers = BTreeMap<String, (builder::Operand, Vec<String>)>;

pub(crate) fn memory_model(buffers: Buffers, budget_bytes: Option<u128>) -> Memory {
    let mut memory = Memory::new();
    for (name, (bytes, reads)) in buffers {
        let reads = reads.iter().map(String::as_str);
        memory = memory.buffer_expr(rs::Name::text(&name), bytes.expr(), reads);
    }
    if let Some(bytes) = budget_bytes {
        memory = memory.with_budget(bytes);
    }
    memory
}

const CYCLE_BUDGET: usize = rs::schedule::CycleAnalysis::DEFAULT_BUDGET;

/// Instances to order, with one required relation or named rules between them.
#[pyclass(frozen, module = "icosa")]
pub(super) struct Problem(pub(super) rs::Problem);

impl Problem {
    fn bindings(
        &self,
        params: Option<Values>,
        named: Option<&Bound<'_, PyDict>>,
    ) -> PyResult<rs::Values> {
        let rules = self.0.rules().iter().map(|rule| rule.pairs().parameters());
        let known = declared(std::iter::once(self.0.domain().parameters()).chain(rules));
        bindings(params, named, Some(&known))
    }
}

#[pymethods]
impl Problem {
    /// Plot scoped rules or check a concrete assignment for conflicts.
    #[pyo3(signature=(params=None, *, conflicts=false, sweep=None, limit=128, **named))]
    #[allow(clippy::too_many_arguments)]
    fn plot(
        &self,
        py: Python<'_>,
        params: Option<Values>,
        conflicts: bool,
        sweep: Option<figure::Sweep<'_>>,
        limit: usize,
        named: Option<&Bound<'_, PyDict>>,
    ) -> PyResult<Figure> {
        let params = self.bindings(params, named)?;
        figure::render(py, params, sweep, limit, |p| {
            icosa_plot::problem(&self.0, p, conflicts, limit)
        })
    }

    #[new]
    #[pyo3(signature=(domain, rules=None, *, dependencies=None))]
    fn new(
        py: Python<'_>,
        domain: &Set,
        rules: Option<Rules<'_>>,
        dependencies: Option<Bound<'_, Relation>>,
    ) -> PyResult<Self> {
        let rules = match (rules, dependencies) {
            (Some(Rules::Dependencies(pairs)), None) | (None, Some(pairs)) => {
                vec![rs::Rule::dependencies(pairs.get().0.clone())]
            }
            (Some(Rules::Named(rules)), None) => rules.into_iter().map(|rule| rule.0).collect(),
            _ => return Err(PyTypeError::new_err("supply exactly one of rules or dependencies")),
        };
        detached(py, || rs::Problem::new(domain.0.clone(), rules)).map(Self)
    }

    pub(super) fn __repr__(&self) -> String {
        format!(
            "Problem(spaces={}, rules={})",
            self.0.domain().spaces().len(),
            self.0.rules().len()
        )
    }

    fn __reduce__<'py>(slf: &Bound<'py, Self>) -> (Bound<'py, PyType>, (Set, Vec<Rule>)) {
        let problem = slf.get();
        (slf.get_type(), (problem.domain(), problem.rules()))
    }

    /// Read a problem in the native text form: a domain and named rules.
    #[staticmethod]
    fn parse(py: Python<'_>, source: &str) -> PyResult<Self> {
        detached(py, || source.parse()).map(Self)
    }

    /// The instances to order.
    #[getter]
    fn domain(&self) -> Set {
        Set(self.0.domain().clone())
    }

    /// The rules, with both ends of every pair inside the domain.
    #[getter]
    fn rules(&self) -> Vec<Rule> {
        self.0.rules().iter().cloned().map(Rule).collect()
    }

    /// Check an execution given as steps of (name, coordinates) events in order.
    #[pyo3(signature=(steps, params=None, *, limit=100_000, **named))]
    fn check_plan(
        &self,
        py: Python<'_>,
        steps: Vec<Vec<(String, Vec<Int>)>>,
        params: Option<Values>,
        limit: usize,
        named: Option<&Bound<'_, PyDict>>,
    ) -> PyResult<CheckedPlan> {
        let fixed = self.bindings(params, named)?;
        let step = |events: Vec<_>| {
            events.into_iter().map(event).collect::<PyResult<_>>().map(Step::Sequence)
        };
        let plan = Plan(steps.into_iter().map(step).collect::<PyResult<_>>()?);
        searching(py, || self.0.check_plan(plan.clone(), &fixed, limit)).map(CheckedPlan)
    }

    /// Find a legal serial order for a finite domain or report a cycle.
    #[pyo3(signature=(params=None, *, limit=100_000, **named))]
    fn linearize(
        &self,
        py: Python<'_>,
        params: Option<Values>,
        limit: usize,
        named: Option<&Bound<'_, PyDict>>,
    ) -> PyResult<CheckedPlan> {
        let fixed = self.bindings(params, named)?;
        searching(py, || self.0.linearize(&fixed, limit)).map(CheckedPlan)
    }

    /// Group independent events by earliest execution time.
    #[pyo3(signature=(params=None, *, limit=100_000, **named))]
    fn wavefronts(
        &self,
        py: Python<'_>,
        params: Option<Values>,
        limit: usize,
        named: Option<&Bound<'_, PyDict>>,
    ) -> PyResult<CheckedPlan> {
        let fixed = self.bindings(params, named)?;
        searching(py, || self.0.wavefronts(&fixed, limit)).map(CheckedPlan)
    }

    /// Search serial orders for low peak live bytes.
    /// Buffers map producer names to (bytes per instance, required read rules).
    #[pyo3(signature=(buffers, params=None, *, budget_bytes=None, limit=100_000, **named))]
    #[allow(clippy::too_many_arguments)]
    fn memory_plan(
        &self,
        py: Python<'_>,
        buffers: Buffers,
        params: Option<Values>,
        budget_bytes: Option<u128>,
        limit: usize,
        named: Option<&Bound<'_, PyDict>>,
    ) -> PyResult<MemoryPlan> {
        let fixed = self.bindings(params, named)?;
        let memory = memory_model(buffers, budget_bytes);
        let plan = searching(py, || Ok(memory.schedule(&self.0, &fixed, limit)))?;
        plan.map(MemoryPlan).map_err(memory_error)
    }

    /// Find a schedule and check it against every required rule.
    ///
    /// Pass "pluto", "feautrier", "auto" or "shared" for default options, or a `Solver`.
    /// Raises Stalled, Exhausted or Limit without a schedule.
    #[pyo3(signature=(solver=rs::Solver::default()), text_signature="($self, solver='pluto')")]
    fn solve(
        &self,
        py: Python<'_>,
        #[pyo3(from_py_with = solver::read)] solver: rs::Solver,
    ) -> PyResult<Schedule> {
        searching(py, || self.0.solve(&solver)).map(Schedule)
    }

    /// Solve once and return the search evidence, also for stalls, conflicts, limits, deadlines
    /// and cancellation. Other failures still raise. `request` sets limits and must be fresh.
    /// Use Request(explain=True) to keep the schedule too.
    #[pyo3(signature=(solver=rs::Solver::default(), *, request=None), text_signature="($self, solver='pluto', *, request=None)")]
    fn explain<'py>(
        &self,
        py: Python<'py>,
        #[pyo3(from_py_with = solver::read)] solver: rs::Solver,
        request: Option<Py<Request>>,
    ) -> PyResult<Bound<'py, PyAny>> {
        let search = || {
            let found = self.0.solve(&solver)?;
            let levels = found.notes().bands.iter().map(|band| band.levels.end).max();
            // Each query records the pair that its level carries.
            (0..levels.unwrap_or(0)).try_for_each(|level| found.is_parallel(level).map(drop))
        };
        let fresh = Request::over(rs::Request::default(), false, None);
        let request = request.as_ref().map_or(&fresh, |request| request.get());
        let (solved, report) = request.explained(py, search)?;
        match solved {
            Ok(())
            | Err(
                rs::Error::Stalled
                | rs::Error::Exhausted
                | rs::Error::Limit(_)
                | rs::Error::Deadline
                | rs::Error::Cancelled,
            ) => evidence(py, &report),
            Err(failure) => Err(error(failure)),
        }
    }

    /// Check a schedule or an injective schedule map against this domain and its required
    /// rules. Raises Violation with the offending pair if one is not ordered.
    fn check(&self, py: Python<'_>, schedule: Order) -> PyResult<()> {
        searching(py, || match &schedule {
            Order::Checked(schedule) => schedule.get().0.check(&self.0),
            Order::Map(map) => rs::Schedule::from_map(self.0.clone(), &map.get().0).map(drop),
        })
    }

    /// Check a supplied strict partial order, including all its transitive pairs.
    fn check_order(&self, py: Python<'_>, order: &Relation) -> PyResult<()> {
        searching(py, || self.0.check_order(&order.0))
    }

    /// Search for a cycle across all assignments consistent with the supplied parameters.
    /// Inspect kind for cycle, acyclic or inconclusive.
    #[pyo3(signature=(params=None, *, budget=CYCLE_BUDGET, **named), text_signature="($self, params=None, *, budget=65536, **named)")]
    fn analyze_cycle(
        &self,
        py: Python<'_>,
        params: Option<Values>,
        budget: usize,
        named: Option<&Bound<'_, PyDict>>,
    ) -> PyResult<CycleAnalysis> {
        let fixed = self.bindings(params, named)?;
        searching(py, || self.0.analyze_cycle(&fixed, budget)).map(CycleAnalysis)
    }

    /// Return a concrete cycle at these parameters, or None for an acyclic input.
    #[pyo3(signature=(params=None, *, limit=10_000, **named))]
    fn diagnose_cycle(
        &self,
        py: Python<'_>,
        params: Option<Values>,
        limit: usize,
        named: Option<&Bound<'_, PyDict>>,
    ) -> PyResult<Option<Conflict>> {
        let fixed = self.bindings(params, named)?;
        searching(py, || self.0.diagnose_cycle(&fixed, limit))
            .map(|conflict| conflict.map(Conflict))
    }

    /// Explain why no clock of a shared solver works for all parameter values.
    #[pyo3(signature=(solver=rs::Solver::Shared(rs::schedule::SharedOptions::default())), text_signature="($self, solver='shared')")]
    fn diagnose_family(
        &self,
        py: Python<'_>,
        #[pyo3(from_py_with = solver::read)] solver: rs::Solver,
    ) -> PyResult<Option<Conflict>> {
        let rs::Solver::Shared(options) = solver else {
            return Err(PyValueError::new_err("a clock family requires the shared solver"));
        };
        searching(py, || self.0.diagnose_family(&options)).map(|conflict| conflict.map(Conflict))
    }
}

/// Rank an objective JSON capture and return the JSON decision and evidence.
#[pyfunction]
pub(super) fn rank(py: Python<'_>, source: &str) -> PyResult<String> {
    let file = detached(py, || RankingFile::from_json(source))?;
    let request = file.request();
    interruptible(py, &request, || file.run(&request))?.map_err(error)
}
