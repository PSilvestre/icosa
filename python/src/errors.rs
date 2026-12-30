//! Failures of the engine as Python exceptions, with their evidence as attributes.
use super::{parameters, point};
use engine as rs;
use pyo3::{
    create_exception,
    exceptions::{PyBaseException, PyNotImplementedError, PyRuntimeError, PyValueError},
    prelude::*,
};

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

pub(super) fn reason(failure: rs::schedule::OrderFailure) -> &'static str {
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
