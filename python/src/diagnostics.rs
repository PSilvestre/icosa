//! Rules in conflict, and the pairs of instances that prove a failure.
use super::{
    Point, Values,
    errors::reason,
    figure::{Figure, render},
    parameters, point,
};
use engine as rs;
use pyo3::prelude::*;
use std::fmt::Write;

/// An inclusion-minimal set of conflicting required rules.
#[pyclass(frozen, module = "icosa")]
pub(super) struct Conflict(pub(super) rs::schedule::Conflict);

#[pymethods]
impl Conflict {
    /// Plot each witness as one required pair.
    #[pyo3(signature=(*, limit=128))]
    fn plot(&self, py: Python<'_>, limit: usize) -> PyResult<Figure> {
        render(py, rs::Values::new(), None, limit, |_| icosa_plot::conflict(&self.0, limit))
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

pub(super) fn witnesses(edges: &[rs::schedule::DependenceWitness]) -> Vec<DependenceWitness> {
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

pub(super) fn summary(
    class: &str,
    kind: &str,
    edges: &[rs::schedule::DependenceWitness],
) -> String {
    match edges {
        [] => format!("{class}({kind})"),
        [edge] => format!("{class}({kind}, {})", witness(edge)),
        [edge, rest @ ..] => format!("{class}({kind}, {}, +{} more)", witness(edge), rest.len()),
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
