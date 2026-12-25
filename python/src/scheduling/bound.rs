//! Schedules that keep the access facts of their instances.
use super::{
    Relation,
    access::Dependences,
    result::{Edit, Schedule, rewrite::Rewrite},
};
use crate::request::searching;
use engine as rs;
use pyo3::prelude::*;

/// A schedule with the access facts of its instances. Every change keeps the facts and their
/// orders, so it can also repeat reads and insert instances.
#[pyclass(frozen, name = "Bound", module = "icosa")]
pub(crate) struct BoundSchedule(rs::schedule::Bound);

#[pymethods]
impl BoundSchedule {
    /// Check the schedule against the orders of `effects` and add them to its problem.
    #[new]
    fn new(py: Python<'_>, schedule: &Schedule, effects: &Dependences) -> PyResult<Self> {
        searching(py, || rs::schedule::Bound::new(schedule.0.clone(), effects.0.clone())).map(Self)
    }

    fn __repr__(&self) -> String {
        format!("Bound({})", self.schedule().__repr__())
    }

    /// The schedule alone.
    #[getter]
    fn schedule(&self) -> Schedule {
        Schedule(self.0.schedule().clone())
    }

    /// The access facts of its instances.
    #[getter]
    fn effects(&self) -> Dependences {
        Dependences(self.0.effects().clone())
    }

    /// Apply the edits in order and check the result once.
    fn edit(&self, py: Python<'_>, edits: Vec<Edit>) -> PyResult<Self> {
        let edits: Vec<_> = edits.into_iter().map(|edit| edit.0).collect();
        searching(py, || self.0.edit(&edits)).map(Self)
    }

    /// Apply all changes, or none.
    fn rewrite(&self, py: Python<'_>, edits: Vec<Rewrite>) -> PyResult<Self> {
        let edits: Vec<_> = edits.into_iter().map(|edit| edit.0).collect();
        searching(py, || self.0.rewrite(&edits)).map(Self)
    }

    /// Repeat pure reads. `contraction` maps each instance of `candidate` to its original.
    fn expand(
        &self,
        py: Python<'_>,
        candidate: &Schedule,
        contraction: &Relation,
        effects: &Dependences,
    ) -> PyResult<Self> {
        searching(py, || self.0.expand(candidate.0.clone(), &contraction.0, &effects.0)).map(Self)
    }

    /// Insert instances at the clock prefixes of length `depth` that `placement` gives them.
    fn extend(
        &self,
        py: Python<'_>,
        candidate: &Schedule,
        placement: &Relation,
        depth: usize,
        effects: &Dependences,
    ) -> PyResult<Self> {
        searching(py, || self.0.extend(candidate.0.clone(), &placement.0, depth, &effects.0))
            .map(Self)
    }
}
