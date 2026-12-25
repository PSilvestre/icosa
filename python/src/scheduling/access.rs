//! Dependences between named accesses to storage.
use super::{Problem, Relation, Rule, Schedule, Set, Values, detached, plot};
use crate::analysis::storage::Times;
use engine as rs;
use pyo3::prelude::*;

#[pyclass(frozen, module = "icosa")]
pub(crate) struct Accesses(rs::Accesses);

#[pymethods]
impl Accesses {
    #[new]
    #[pyo3(signature=(*,reads=None,must_writes=None,may_writes=None,kills=None,entry=None,exit=None,sites=None,phases=None))]
    #[allow(clippy::too_many_arguments)]
    fn new(
        reads: Option<&Relation>,
        must_writes: Option<&Relation>,
        may_writes: Option<&Relation>,
        kills: Option<&Relation>,
        entry: Option<&Set>,
        exit: Option<&Set>,
        sites: Option<&Relation>,
        phases: Option<&Relation>,
    ) -> Self {
        let map = |r: Option<&Relation>| r.map(|r| r.0.clone()).unwrap_or_default();
        Self(rs::Accesses {
            reads: map(reads),
            must_writes: map(must_writes),
            may_writes: map(may_writes),
            kills: map(kills),
            entry: entry.map(|s| s.0.clone()).unwrap_or_default(),
            exit: exit.map(|s| s.0.clone()).unwrap_or_default(),
            sites: map(sites),
            phases: map(phases),
        })
    }

    /// Compare conflicting accesses in the original order. The times must cover the domain.
    fn analyze(&self, py: Python<'_>, domain: &Set, times: &Times) -> PyResult<Dependences> {
        detached(py, || self.0.analyze(&domain.0, &times.0)).map(Dependences)
    }

    /// Use a strict order that includes all its transitive pairs.
    fn analyze_order(
        &self,
        py: Python<'_>,
        domain: &Set,
        order: &Relation,
    ) -> PyResult<Dependences> {
        detached(py, || self.0.analyze_order(&domain.0, &order.0)).map(Dependences)
    }
}

pub(crate) use super::Dependences;
#[pymethods]
impl Dependences {
    /// Show flow, anti and output dependences and any unordered conflicts.
    #[pyo3(signature=(params=None, *, sweep=None, limit=128))]
    fn plot(
        &self,
        py: Python<'_>,
        params: Option<Values>,
        sweep: Option<plot::Sweep<'_>>,
        limit: usize,
    ) -> PyResult<plot::Figure> {
        plot::render(py, params, sweep, limit, |p| icosa_plot::dependences(&self.0, p, limit))
    }

    fn __repr__(&self) -> String {
        format!("Dependences(visited_pairs={})", self.visited_pairs())
    }

    #[pyo3(signature=(rules=None))]
    fn problem(&self, py: Python<'_>, rules: Option<Vec<Rule>>) -> PyResult<Problem> {
        let rules = rules.unwrap_or_default().into_iter().map(|rule| rule.0);
        detached(py, || self.0.problem_with(rules)).map(Problem)
    }
    /// Raise Violation if the schedule does not keep every dependence.
    fn check(&self, py: Python<'_>, schedule: &Schedule) -> PyResult<()> {
        detached(py, || self.0.check(&schedule.0))
    }
    #[getter]
    fn visited_pairs(&self) -> usize {
        self.0.visited_pairs()
    }
    #[getter]
    fn raw(&self) -> Relation {
        Relation(self.0.raw().clone())
    }
    #[getter]
    fn war(&self) -> Relation {
        Relation(self.0.war().clone())
    }
    #[getter]
    fn waw(&self) -> Relation {
        Relation(self.0.waw().clone())
    }
    #[getter]
    fn live_in(&self) -> Relation {
        Relation(self.0.live_in().clone())
    }
    #[getter]
    fn live_out(&self) -> Relation {
        Relation(self.0.live_out().clone())
    }
    #[getter]
    fn ambiguous(&self) -> Relation {
        Relation(self.0.ambiguous().clone())
    }
    #[getter]
    fn must(&self) -> Relation {
        Relation(self.0.flow().must.clone())
    }
    #[getter]
    fn may(&self) -> Relation {
        Relation(self.0.flow().may.clone())
    }
    #[getter]
    fn no_source(&self) -> Relation {
        Relation(self.0.flow().no_source.clone())
    }
    #[getter]
    fn may_no_source(&self) -> Relation {
        Relation(self.0.flow().may_no_source.clone())
    }
    #[getter]
    fn killed(&self) -> Relation {
        Relation(self.0.flow().killed.clone())
    }
}
