//! Preserve the engine's failure kinds and concrete evidence across the Python boundary.
use super::{Point, Values, parameters, plot, point, request::detached, scheduling::Problem};
use engine as rs;
use pyo3::{
    create_exception,
    exceptions::{
        PyBaseException, PyNotImplementedError, PyRuntimeError, PyTypeError, PyValueError,
    },
    prelude::*,
};
use rs::schedule::explain::Explanation;
use std::fmt::Write;

create_exception!(
    icosa,
    Error,
    PyRuntimeError,
    "An operation without a result. Invalid input raises ValueError and unsupported input NotImplementedError instead."
);
create_exception!(icosa, Cancelled, Error, "The request was cancelled.");
create_exception!(icosa, Deadline, Error, "The request ran past its deadline.");
create_exception!(
    icosa,
    Limit,
    Error,
    "A limit stopped the operation before it could decide. Has resource, requested_bytes and available_bytes."
);
create_exception!(
    icosa,
    MemoryBudget,
    Error,
    "No order tried fits the memory budget. Has budget and reserved, in bytes."
);
create_exception!(icosa, Unbounded, Error, "The result ranges over infinitely many integers.");
create_exception!(
    icosa,
    Cycle,
    Error,
    "Required pairs form a cycle, so no schedule exists. Has edges, each a (before, rule, after)."
);
create_exception!(
    icosa,
    Stalled,
    Error,
    "The affine search could not extend its rows. A schedule can still exist."
);
create_exception!(
    icosa,
    Exhausted,
    Error,
    "No clock of the selected family works. A schedule can still exist."
);
create_exception!(
    icosa,
    Violation,
    Error,
    "An order fails a required pair. Has rule, before, after, parameters and reason."
);

fn with_details(
    exception: PyErr,
    populate: impl FnOnce(&Bound<'_, PyBaseException>) -> PyResult<()>,
) -> PyErr {
    match Python::attach(|py| populate(exception.value(py))) {
        Ok(()) => exception,
        Err(error) => error,
    }
}

pub(super) fn error(e: rs::Error) -> PyErr {
    let message = e.to_string();
    match e {
        rs::Error::Unsupported(_) => PyNotImplementedError::new_err(message),
        rs::Error::Invalid(_) | rs::Error::Missing(_) => PyValueError::new_err(message),
        rs::Error::Cancelled => Cancelled::new_err(message),
        rs::Error::Deadline => Deadline::new_err(message),
        rs::Error::Limit(resource) => with_details(Limit::new_err(message), |err| {
            let (resource, requested, available) = match resource {
                rs::runtime::Limit::Workspace { requested, available } => {
                    ("solver workspace".to_owned(), Some(requested), Some(available))
                }
                other => (other.to_string(), None, None),
            };
            err.setattr("resource", resource)?;
            err.setattr("requested_bytes", requested)?;
            err.setattr("available_bytes", available)
        }),
        rs::Error::Unbounded => Unbounded::new_err(message),
        rs::Error::Cycle(path) => with_details(Cycle::new_err(message), |err| {
            let edges: Vec<_> =
                path.iter().map(|(a, rule, b)| (point(a), rule.to_string(), point(b))).collect();
            err.setattr("edges", edges)
        }),
        rs::Error::Stalled => Stalled::new_err(message),
        rs::Error::Exhausted => Exhausted::new_err(message),
        rs::Error::Violation(pair) => with_details(Violation::new_err(message), |err| {
            err.setattr("rule", pair.rule.map(|rule| rule.to_string()))?;
            err.setattr("before", point(&pair.before))?;
            err.setattr("after", point(&pair.after))?;
            err.setattr("parameters", parameters(&pair.parameters))?;
            err.setattr("reason", reason(pair.reason))
        }),
        _ => Error::new_err(message),
    }
}

pub(super) fn memory_error(e: planning::memory::Error) -> PyErr {
    let message = e.to_string();
    match e {
        planning::memory::Error::Icosa(e) => error(e),
        planning::memory::Error::Budget { budget, reserved } => {
            with_details(MemoryBudget::new_err(message), |err| {
                err.setattr("budget", budget)?;
                err.setattr("reserved", reserved)
            })
        }
    }
}

fn reason(failure: rs::schedule::OrderFailure) -> &'static str {
    match failure {
        rs::schedule::OrderFailure::MissingClock => "missing_clock",
        rs::schedule::OrderFailure::Reversed => "reversed",
        rs::schedule::OrderFailure::Unordered => "unordered",
    }
}

/// The category and message of an engine failure that reached Python, or None for any
/// other exception. The names are those of the engine.
pub(super) fn failure(exception: &PyErr) -> Option<(&'static str, String)> {
    Python::attach(|py| {
        let value = exception.value(py);
        let tied = value.getattr("reason").and_then(|reason| reason.eq("unordered"));
        let violation = if matches!(tied, Ok(true)) { "unordered" } else { "violation" };
        let names = [
            (py.get_type::<Stalled>(), "stalled"),
            (py.get_type::<Limit>(), "limit"),
            (py.get_type::<Cycle>(), "cycle"),
            (py.get_type::<Exhausted>(), "exhausted"),
            (py.get_type::<Violation>(), violation),
            (py.get_type::<Cancelled>(), "cancelled"),
            (py.get_type::<Deadline>(), "deadline"),
            (py.get_type::<MemoryBudget>(), "memory_budget"),
            (py.get_type::<Unbounded>(), "unbounded"),
            (py.get_type::<Error>(), "internal"),
            (py.get_type::<PyNotImplementedError>(), "unsupported"),
            (py.get_type::<PyValueError>(), "invalid_input"),
        ];
        let (_, name) = names.iter().find(|(class, _)| exception.is_instance(py, class))?;
        Some((*name, value.to_string()))
    })
}

/// Search evidence as Python dictionaries and lists.
pub(super) fn evidence<'py>(py: Python<'py>, report: &Explanation) -> PyResult<Bound<'py, PyAny>> {
    let json = serde_json::to_string(report).map_err(|e| PyValueError::new_err(e.to_string()))?;
    py.import("json")?.call_method1("loads", (json,))
}

/// An inclusion-minimal set of conflicting required rules.
#[pyclass(frozen, module = "icosa")]
pub(super) struct Conflict(pub(super) rs::schedule::Conflict);

#[pymethods]
impl Conflict {
    /// Plot each witness as one required pair.
    #[pyo3(signature=(*, limit=128))]
    fn plot(&self, py: Python<'_>, limit: usize) -> PyResult<plot::Figure> {
        plot::render(py, rs::Values::new(), None, limit, |_| icosa_plot::conflict(&self.0, limit))
    }

    fn __repr__(&self) -> String {
        summary("Conflict", self.kind(), self.0.witnesses())
    }

    /// "cycle" for a closed walk of instances, or "exhausted" for a clock family.
    #[getter]
    fn kind(&self) -> &'static str {
        match self.0.kind() {
            rs::schedule::ConflictKind::Cycle => "cycle",
            rs::schedule::ConflictKind::Exhausted => "exhausted",
        }
    }

    /// The names of the conflicting rules, in declaration order.
    #[getter]
    fn rules(&self) -> Vec<String> {
        self.0.rules().iter().map(ToString::to_string).collect()
    }

    /// Cycle edges in order, or one counterexample per required rule.
    #[getter]
    fn witnesses(&self) -> Vec<DependenceWitness> {
        witnesses(self.0.witnesses())
    }

    /// The clock that each witness rejects, as coefficients and ordered statement offsets.
    /// Empty for a cycle.
    #[getter]
    fn clocks(&self) -> Vec<Clock> {
        let clocks = self.0.clocks().iter().map(|clock| {
            let offsets = clock.order.iter().map(|(name, x)| (name.to_string(), *x)).collect();
            (clock.coefficients.clone(), offsets)
        });
        clocks.collect()
    }
}

fn witnesses(edges: &[rs::schedule::DependenceWitness]) -> Vec<DependenceWitness> {
    edges.iter().cloned().map(DependenceWitness).collect()
}

fn witness(edge: &rs::schedule::DependenceWitness) -> String {
    let mut text = format!("{} requires {} before {}", edge.rule, edge.before, edge.after);
    for (i, (name, x)) in edge.parameters.iter().enumerate() {
        let separator = if i == 0 { " at " } else { ", " };
        write!(text, "{separator}{name}={x}").unwrap();
    }
    text
}

fn summary(class: &str, kind: &str, edges: &[rs::schedule::DependenceWitness]) -> String {
    match edges {
        [] => format!("{class}({kind})"),
        [edge] => format!("{class}({kind}, {})", witness(edge)),
        [edge, rest @ ..] => format!("{class}({kind}, {}, +{} more)", witness(edge), rest.len()),
    }
}

/// A symbolic search for a cycle at one shared parameter assignment.
#[pyclass(frozen, module = "icosa")]
pub(super) struct CycleAnalysis(pub(super) rs::schedule::CycleAnalysis);

impl CycleAnalysis {
    fn edges(&self) -> &[rs::schedule::DependenceWitness] {
        match &self.0 {
            rs::schedule::CycleAnalysis::Cycle(proof) => proof.witnesses(),
            _ => &[],
        }
    }
}

#[pymethods]
impl CycleAnalysis {
    fn __repr__(&self) -> String {
        summary("CycleAnalysis", self.kind(), self.edges())
    }

    fn __bool__(&self) -> PyResult<bool> {
        Err(PyTypeError::new_err("inspect .kind for cycle, acyclic or inconclusive"))
    }

    /// "cycle", "acyclic" or "inconclusive".
    #[getter]
    fn kind(&self) -> &'static str {
        match &self.0 {
            rs::schedule::CycleAnalysis::Cycle(_) => "cycle",
            rs::schedule::CycleAnalysis::Acyclic => "acyclic",
            rs::schedule::CycleAnalysis::Inconclusive => "inconclusive",
        }
    }

    /// One complete binding for the cycle, or None without a proof.
    #[getter]
    fn parameters(&self) -> Option<Values> {
        self.edges().first().map(|edge| parameters(&edge.parameters))
    }

    /// Required edges in traversal order, empty unless a cycle was found.
    #[getter]
    fn witnesses(&self) -> Vec<DependenceWitness> {
        witnesses(self.edges())
    }

    /// The instances and rules of the cycle as a problem of its own, or None without a cycle.
    fn problem(&self, py: Python<'_>) -> PyResult<Option<Problem>> {
        let rs::schedule::CycleAnalysis::Cycle(proof) = &self.0 else { return Ok(None) };
        detached(py, || proof.problem()).map(|problem| Some(Problem(problem)))
    }
}

type Clock = (Vec<i64>, Vec<(String, i64)>);

/// One pair that a rule requires, at one parameter assignment.
#[pyclass(frozen, module = "icosa")]
pub(super) struct DependenceWitness(pub(super) rs::schedule::DependenceWitness);

#[pymethods]
impl DependenceWitness {
    fn __repr__(&self) -> String {
        format!("DependenceWitness({})", witness(&self.0))
    }

    /// The name of the rule.
    #[getter]
    fn rule(&self) -> String {
        self.0.rule.to_string()
    }

    /// The instance that must run first.
    #[getter]
    fn before(&self) -> Point {
        point(&self.0.before)
    }

    /// The instance that must run second.
    #[getter]
    fn after(&self) -> Point {
        point(&self.0.after)
    }

    /// The value of every parameter.
    #[getter]
    fn parameters(&self) -> Values {
        parameters(&self.0.parameters)
    }
}

/// A required pair that is out of order at one parameter assignment.
#[pyclass(frozen, module = "icosa")]
pub(super) struct OrderWitness(pub(super) rs::schedule::OrderWitness);

#[pymethods]
impl OrderWitness {
    pub(super) fn __repr__(&self) -> String {
        format!("OrderWitness({}, {})", self.0, self.reason())
    }

    /// The name of the rule, or None if the query had no named rule.
    #[getter]
    fn rule(&self) -> Option<String> {
        self.0.rule.map(|rule| rule.to_string())
    }

    /// The instance that must run first.
    #[getter]
    fn before(&self) -> Point {
        point(&self.0.before)
    }

    /// The instance that must run second.
    #[getter]
    fn after(&self) -> Point {
        point(&self.0.after)
    }

    /// The value of every parameter.
    #[getter]
    fn parameters(&self) -> Values {
        parameters(&self.0.parameters)
    }

    /// "missing_clock", "reversed" or "unordered".
    #[getter]
    fn reason(&self) -> &'static str {
        reason(self.0.reason)
    }
}
