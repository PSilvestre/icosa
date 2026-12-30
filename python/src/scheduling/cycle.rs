//! A symbolic search for a cycle of required pairs.
use super::Problem;
use crate::{
    Values,
    diagnostics::{DependenceWitness, summary, witnesses},
    parameters,
    request::detached,
};
use engine as rs;
use pyo3::{exceptions::PyTypeError, prelude::*};

/// A symbolic search for a cycle at one shared parameter assignment.
#[pyclass(frozen, module = "icosa")]
pub(crate) struct CycleAnalysis(pub(super) rs::schedule::CycleAnalysis);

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
