//! Preserve the engine's failure kinds and concrete evidence across the Python boundary.
use super::{Point, Values, detached, parameters, plot, point, scheduling::Problem};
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

create_exception!(icosa, Cancelled, PyRuntimeError);
create_exception!(icosa, Deadline, PyRuntimeError);
create_exception!(icosa, BudgetExceeded, PyRuntimeError);
create_exception!(icosa, MemoryBudgetExceeded, PyRuntimeError);
create_exception!(icosa, Unbounded, PyRuntimeError);
create_exception!(icosa, Cycle, PyRuntimeError);
create_exception!(icosa, Stalled, PyRuntimeError);
create_exception!(icosa, Exhausted, PyRuntimeError);
create_exception!(icosa, Violation, PyRuntimeError);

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
    let reason = e.to_string();
    match e {
        rs::Error::Unsupported(_) => PyNotImplementedError::new_err(reason),
        rs::Error::Invalid(_) | rs::Error::Missing(_) => PyValueError::new_err(reason),
        rs::Error::Cancelled => Cancelled::new_err(reason),
        rs::Error::Deadline => Deadline::new_err(reason),
        rs::Error::Limit(resource) => with_details(BudgetExceeded::new_err(reason), |err| {
            let (resource, requested, available) = match resource {
                rs::LimitReason::Workspace { requested, available } => {
                    ("solver workspace".to_owned(), Some(requested), Some(available))
                }
                other => (other.to_string(), None, None),
            };
            err.setattr("resource", resource)?;
            err.setattr("requested_bytes", requested)?;
            err.setattr("available_bytes", available)
        }),
        rs::Error::MemoryBudget { budget, reserved } => {
            with_details(MemoryBudgetExceeded::new_err(reason), |err| {
                err.setattr("budget", budget)?;
                err.setattr("reserved", reserved)
            })
        }
        rs::Error::Unbounded => Unbounded::new_err(reason),
        rs::Error::Cycle(path) => with_details(Cycle::new_err(reason), |err| {
            let edges: Vec<_> =
                path.iter().map(|(a, rule, b)| (point(a), rule.to_string(), point(b))).collect();
            err.setattr("edges", edges)
        }),
        rs::Error::Stalled => Stalled::new_err(reason),
        rs::Error::Exhausted => Exhausted::new_err(reason),
        rs::Error::Violation { rule, before, after, parameters: params, unordered } => {
            with_details(Violation::new_err(reason), |err| {
                err.setattr("rule", rule.to_string())?;
                err.setattr("before", point(&before))?;
                err.setattr("after", point(&after))?;
                err.setattr("parameters", parameters(&params))?;
                err.setattr("unordered", unordered)
            })
        }
        _ => PyRuntimeError::new_err(reason),
    }
}

/// The category and message of an engine failure that reached Python, or None for any
/// other exception. The names are those of the engine.
pub(super) fn failure(exception: &PyErr) -> Option<(&'static str, String)> {
    Python::attach(|py| {
        let value = exception.value(py);
        let unordered = value.getattr("unordered").and_then(|flag| flag.is_truthy());
        let violation = if matches!(unordered, Ok(true)) { "unordered" } else { "violation" };
        let names = [
            (py.get_type::<Stalled>(), "stalled"),
            (py.get_type::<BudgetExceeded>(), "limit"),
            (py.get_type::<Cycle>(), "cycle"),
            (py.get_type::<Exhausted>(), "exhausted"),
            (py.get_type::<Violation>(), violation),
            (py.get_type::<Cancelled>(), "cancelled"),
            (py.get_type::<Deadline>(), "deadline"),
            (py.get_type::<MemoryBudgetExceeded>(), "memory_budget"),
            (py.get_type::<Unbounded>(), "unbounded"),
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
    #[pyo3(signature=(*, limit=128))]
    fn plot(&self, py: Python<'_>, limit: usize) -> PyResult<plot::Figure> {
        plot::render(py, None, None, limit, |_| icosa_plot::conflict(&self.0, limit))
    }

    fn __repr__(&self) -> String {
        summary("Conflict", self.kind(), self.0.witnesses())
    }

    #[getter]
    fn kind(&self) -> &'static str {
        match self.0.kind() {
            rs::schedule::ConflictKind::Cycle => "cycle",
            rs::schedule::ConflictKind::Exhausted => "exhausted",
        }
    }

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

#[pyclass(frozen, module = "icosa")]
pub(super) struct DependenceWitness(rs::schedule::DependenceWitness);

#[pymethods]
impl DependenceWitness {
    fn __repr__(&self) -> String {
        witness(&self.0)
    }

    #[getter]
    fn rule(&self) -> String {
        self.0.rule.to_string()
    }
    #[getter]
    fn before(&self) -> Point {
        point(&self.0.before)
    }
    #[getter]
    fn after(&self) -> Point {
        point(&self.0.after)
    }
    #[getter]
    fn parameters(&self) -> Values {
        parameters(&self.0.parameters)
    }
}
