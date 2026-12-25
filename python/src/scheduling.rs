//! Problems with named rules, and the queries and solvers that take one.
use super::diagnostics::{Conflict, CycleAnalysis, evidence};
use super::{Relation, Set, Values, builder, detached, error, plot, values};
pub(super) mod access;
pub(super) mod loops;
pub(super) mod result;

pub(super) mod solver;
use engine as rs;
use pyo3::{
    exceptions::{PyTypeError, PyValueError},
    prelude::*,
};
use result::{CheckedPlan, MemoryPlan, Schedule};
use rs::schedule::{explain::Explanation, memory::Memory};
use std::collections::BTreeMap;

#[pyclass(frozen, from_py_object, module = "icosa")]
#[derive(Clone)]
pub(super) struct Rule(rs::Rule);
#[pymethods]
impl Rule {
    fn __repr__(&self) -> String {
        format!("Rule({:?}, {})", self.0.kind(), self.0.name())
    }

    #[staticmethod]
    fn before(name: String, pairs: &Relation) -> Self {
        Self(rs::Rule::before(name.as_str(), pairs.0.clone()))
    }
    #[staticmethod]
    fn align(name: String, pairs: &Relation) -> Self {
        Self(rs::Rule::align(name.as_str(), pairs.0.clone()))
    }
    #[staticmethod]
    fn near(name: String, pairs: &Relation) -> Self {
        Self(rs::Rule::near(name.as_str(), pairs.0.clone()))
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

/// Reuse one domain with a required relation or named rules.
#[pyclass(frozen, module = "icosa")]
pub(super) struct Problem(pub(super) rs::Problem);

#[pymethods]
impl Problem {
    /// Plot scoped rules or check a concrete assignment for conflicts.
    #[pyo3(signature=(params=None, *, conflicts=false, sweep=None, limit=128))]
    fn plot(
        &self,
        py: Python<'_>,
        params: Option<Values>,
        conflicts: bool,
        sweep: Option<plot::Sweep<'_>>,
        limit: usize,
    ) -> PyResult<plot::Figure> {
        plot::render(py, params, sweep, limit, |p| {
            icosa_plot::problem(&self.0, p, conflicts, limit)
        })
    }

    #[new]
    #[pyo3(signature=(domain, rules=None, *, dependencies=None))]
    fn new<'py>(
        domain: &Set,
        rules: Option<Rules<'py>>,
        dependencies: Option<Bound<'py, Relation>>,
    ) -> PyResult<Self> {
        match (rules, dependencies) {
            (Some(Rules::Dependencies(pairs)), None) | (None, Some(pairs)) => {
                rs::Problem::from_dependencies(domain.0.clone(), pairs.get().0.clone())
            }
            (Some(Rules::Named(rules)), None) => {
                rs::Problem::new(domain.0.clone(), rules.into_iter().map(|r| r.0))
            }
            _ => return Err(PyTypeError::new_err("supply exactly one of rules or dependencies")),
        }
        .map(Self)
        .map_err(error)
    }
    pub(super) fn __repr__(&self) -> String {
        format!(
            "Problem(spaces={}, rules={})",
            self.0.domain().spaces().len(),
            self.0.rules().len()
        )
    }
    #[staticmethod]
    fn parse(source: &str) -> PyResult<Self> {
        source.parse().map(Self).map_err(error)
    }
    /// Find a legal serial order for a finite domain or report a cycle.
    #[pyo3(signature=(params=None, *, limit=100_000))]
    fn linearize(
        &self,
        py: Python<'_>,
        params: Option<Values>,
        limit: usize,
    ) -> PyResult<CheckedPlan> {
        detached(py, || self.0.linearize(&values(params), limit)).map(CheckedPlan)
    }

    /// Group independent events by earliest execution time.
    #[pyo3(signature=(params=None, *, limit=100_000))]
    fn wavefronts(
        &self,
        py: Python<'_>,
        params: Option<Values>,
        limit: usize,
    ) -> PyResult<CheckedPlan> {
        detached(py, || self.0.wavefronts(&values(params), limit)).map(CheckedPlan)
    }

    /// Search serial orders for low peak live bytes.
    /// Buffers map producer names to (bytes per instance, required read rules).
    #[pyo3(signature=(buffers, params=None, *, budget_bytes=None, limit=100_000))]
    fn memory_plan(
        &self,
        py: Python<'_>,
        buffers: Buffers,
        params: Option<Values>,
        budget_bytes: Option<u128>,
        limit: usize,
    ) -> PyResult<MemoryPlan> {
        let memory = memory_model(buffers, budget_bytes);
        detached(py, || memory.schedule(&self.0, &values(params), limit)).map(MemoryPlan)
    }

    /// Find a schedule and check it against every required rule.
    ///
    /// Pass "pluto", "feautrier", "auto" or "shared" for default options, or a `Solver`.
    /// Raises Stalled, Exhausted, Cycle or BudgetExceeded without a schedule.
    #[pyo3(signature=(solver=rs::Solver::default()))]
    fn solve(
        &self,
        py: Python<'_>,
        #[pyo3(from_py_with = solver::read)] solver: rs::Solver,
    ) -> PyResult<Schedule> {
        detached(py, || self.0.solve(&solver)).map(Schedule)
    }

    /// Solve once and return the search evidence, also for stalls, conflicts and limits.
    /// Other failures still raise. Use Request(explain=True) to keep the schedule too.
    #[pyo3(signature=(solver=rs::Solver::default()))]
    fn explain<'py>(
        &self,
        py: Python<'py>,
        #[pyo3(from_py_with = solver::read)] solver: rs::Solver,
    ) -> PyResult<Bound<'py, PyAny>> {
        // An allowance counts work also outside a request. The band flags record the pairs
        // that each level carries.
        let solve = || self.0.solve(&solver).and_then(|found| result::bands(&found));
        let (solved, report) =
            py.detach(|| Explanation::run(|| rs::runtime::with_budget(usize::MAX, solve)));
        match solved {
            Ok(_)
            | Err(
                rs::Error::Stalled
                | rs::Error::Exhausted
                | rs::Error::Cycle(_)
                | rs::Error::Limit(_),
            ) => evidence(py, &report),
            Err(failure) => Err(error(failure)),
        }
    }

    /// Check a schedule or an injective schedule map against this domain and its required
    /// rules. Raises Violation with the offending pair if one is not ordered.
    fn check(&self, py: Python<'_>, schedule: Order) -> PyResult<()> {
        detached(py, || match &schedule {
            Order::Checked(schedule) => schedule.get().0.check(&self.0),
            Order::Map(map) => rs::Schedule::from_map(self.0.clone(), &map.get().0).map(drop),
        })
    }

    /// Check a supplied strict partial order, including all its transitive pairs.
    fn check_order(&self, py: Python<'_>, order: &Relation) -> PyResult<()> {
        detached(py, || self.0.check_order(&order.0))
    }

    /// Search for a cycle across all assignments consistent with the supplied parameters.
    /// Inspect kind for cycle, acyclic or inconclusive.
    #[pyo3(signature=(params=None, *, budget=CYCLE_BUDGET))]
    fn analyze_cycle(
        &self,
        py: Python<'_>,
        params: Option<Values>,
        budget: usize,
    ) -> PyResult<CycleAnalysis> {
        detached(py, || self.0.analyze_cycle(&values(params), budget)).map(CycleAnalysis)
    }

    /// Return a concrete cycle at these parameters, or None for an acyclic input.
    #[pyo3(signature=(params=None, *, limit=10_000))]
    fn diagnose_cycle(
        &self,
        py: Python<'_>,
        params: Option<Values>,
        limit: usize,
    ) -> PyResult<Option<Conflict>> {
        detached(py, || self.0.diagnose_cycle(&values(params), limit))
            .map(|conflict| conflict.map(Conflict))
    }

    /// Explain why no clock of a shared solver works for all parameter values.
    #[pyo3(signature=(solver=rs::Solver::Shared(rs::SharedOptions::default())))]
    fn diagnose_family(
        &self,
        py: Python<'_>,
        #[pyo3(from_py_with = solver::read)] solver: rs::Solver,
    ) -> PyResult<Option<Conflict>> {
        let rs::Solver::Shared(options) = solver else {
            return Err(PyValueError::new_err("a clock family requires the shared solver"));
        };
        detached(py, || self.0.diagnose_family(&options)).map(|conflict| conflict.map(Conflict))
    }
}

/// Rank an objective JSON capture and return the JSON decision and evidence.
#[pyfunction]
pub(super) fn rank(py: Python<'_>, source: &str) -> PyResult<String> {
    detached(py, || rs::schedule::objectives::rank_json(source))
}

#[pyclass(frozen, module = "icosa")]
pub(crate) struct Dependences(pub(crate) rs::Dependences);
