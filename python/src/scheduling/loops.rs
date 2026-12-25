//! Pseudocode for the same integer scans that drive source emission.
use engine::{
    self as rs, Affine,
    algebra::{Condition, Floor},
    schedule::LoopIndex,
};

fn index(axis: LoopIndex) -> String {
    match axis {
        LoopIndex::Outer(i) => format!("t{i}"),
        LoopIndex::Coordinate(i) => format!("x{i}"),
        LoopIndex::Floor(i) => format!("q{i}"),
        LoopIndex::Parameter(name) => format!("${name}"),
    }
}

pub(super) fn describe(nodes: &[rs::schedule::LoopNode]) -> String {
    if nodes.is_empty() {
        return "pass".to_owned();
    }
    nodes.iter().map(ToString::to_string).collect::<Vec<_>>().join("\n")
}

use crate::{
    Int as Integer, big,
    inspection::{Tuple, predicate, tuple},
};
use pyo3::{prelude::*, types::PyTuple};

fn form(py: Python<'_>, f: &Affine) -> PyResult<(Integer, Tuple)> {
    Ok((
        big(f.intercept()),
        PyTuple::new(py, LoopIndex::terms(f).map(|(axis, k)| (index(axis), big(k))))?.unbind(),
    ))
}

fn floor(py: Python<'_>, f: &Floor) -> PyResult<((Integer, Tuple), Integer)> {
    Ok((form(py, &f.numerator)?, big(&f.divisor)))
}

fn conditions(py: Python<'_>, guards: &[Condition]) -> PyResult<Tuple> {
    tuple(
        py,
        guards.iter().map(|c| {
            let (op, d) = predicate(&c.test);
            Ok((op, d, form(py, &c.form)?))
        }),
    )
}

/// An immutable loop instruction. Only fields applicable to its kind are populated.
#[pyclass(frozen, get_all, module = "icosa")]
pub(crate) struct LoopNode {
    /// "let", "scan", "if" or "call".
    kind: &'static str,
    /// The name that a let or scan binds in its body.
    index: Option<String>,
    /// The floor that a let computes, as (linear form, divisor).
    value: Option<Py<PyTuple>>,
    /// The alternatives of an if, each a conjunction of tests.
    guards: Option<Tuple>,
    /// The ranges of a scan, as (lower bounds, upper bounds, phase, step, guards).
    ranges: Option<Tuple>,
    /// The statement that a call runs.
    name: Option<String>,
    /// The number of coordinates of the call.
    arity: Option<usize>,
    /// The instructions inside.
    body: Tuple,
}

#[pymethods]
impl LoopNode {
    fn __repr__(&self) -> String {
        format!("LoopNode({})", self.kind)
    }
}

pub(crate) fn tree(py: Python<'_>, nodes: &[rs::schedule::LoopNode]) -> PyResult<Tuple> {
    tuple(
        py,
        nodes.iter().map(|node| {
            let mut view = LoopNode {
                kind: "call",
                index: None,
                value: None,
                guards: None,
                ranges: None,
                name: None,
                arity: None,
                body: PyTuple::empty(py).unbind(),
            };
            match node {
                rs::schedule::LoopNode::Call { name, arity } => {
                    view.name = Some(name.to_string());
                    view.arity = Some(*arity);
                }
                rs::schedule::LoopNode::Let { index: axis, value, body } => {
                    view.kind = "let";
                    view.index = Some(index(*axis));
                    view.value = Some(floor(py, value)?.into_pyobject(py)?.unbind());
                    view.body = tree(py, body)?;
                }
                rs::schedule::LoopNode::If { any, body } => {
                    view.kind = "if";
                    view.guards = Some(tuple(py, any.iter().map(|all| conditions(py, all)))?);
                    view.body = tree(py, body)?;
                }
                rs::schedule::LoopNode::Scan { index: axis, ranges, body, .. } => {
                    view.kind = "scan";
                    view.index = Some(index(*axis));
                    view.ranges = Some(tuple(
                        py,
                        ranges.iter().map(|r| {
                            let bounds =
                                |terms: &[Floor]| tuple(py, terms.iter().map(|f| floor(py, f)));
                            Ok((
                                bounds(&r.lower)?,
                                bounds(&r.upper)?,
                                form(py, &r.phase)?,
                                big(&r.step),
                                conditions(py, &r.guard)?,
                            ))
                        }),
                    )?);
                    view.body = tree(py, body)?;
                }
            }
            Ok(view)
        }),
    )
}
