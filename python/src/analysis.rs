//! Scope and demand use the same Rust graph across repeated queries.
pub(super) mod storage;

use crate::{
    Relation, Set, Values, bindings, declared, figure,
    request::{detached, searching},
};
use engine as rs;
use pyo3::{exceptions::PyValueError, prelude::*, sync::PyOnceLock, types::PyDict};
use std::collections::BTreeSet;
use std::sync::Arc;

type Spaces = Arc<[rs::Space]>;

#[derive(FromPyObject)]
enum SpaceKey {
    Name(String),
    Tuple((String, usize)),
}

impl SpaceKey {
    fn resolve(self, spaces: &[rs::Space]) -> PyResult<&rs::Space> {
        let (name, arity) = match self {
            Self::Name(name) => (name, None),
            Self::Tuple((name, arity)) => (name, Some(arity)),
        };
        let id = rs::Name::text(&name);
        let mut matches =
            spaces.iter().filter(|s| s.name() == id && arity.is_none_or(|a| a == s.arity()));
        let space = matches
            .next()
            .ok_or_else(|| PyValueError::new_err(format!("undeclared demand space {name:?}")))?;
        if matches.next().is_some() {
            return Err(PyValueError::new_err(format!(
                "ambiguous space {name:?}, select a unique (name, arity)"
            )));
        }
        Ok(space)
    }
}

/// Index the declared tuple domains once to clip both endpoints of many relations.
#[pyclass(frozen, module = "icosa")]
pub(super) struct Scope(rs::algebra::Scope, Spaces);

#[pymethods]
impl Scope {
    fn __repr__(&self) -> String {
        format!("Scope(spaces={})", self.1.len())
    }

    #[new]
    fn new(py: Python<'_>, domain: &Set) -> PyResult<Self> {
        detached(py, || {
            Ok(Self(rs::algebra::Scope::new(&domain.0)?, domain.0.spaces().cloned().collect()))
        })
    }

    /// Keep pairs whose source and target both lie in the declared domains.
    fn restrict(&self, py: Python<'_>, pairs: &Relation) -> PyResult<Relation> {
        detached(py, || self.0.restrict(&pairs.0)).map(Relation)
    }

    /// Follow pairs from seeds inside the scope and keep only declared targets.
    fn image(&self, py: Python<'_>, pairs: &Relation, seeds: &Set) -> PyResult<Set> {
        detached(py, || self.0.image(&pairs.0, &seeds.0)).map(Set)
    }
}

#[derive(FromPyObject)]
enum Domain {
    Points(Py<Set>),
    Prepared(Py<Scope>),
}

/// A graph of reads from consumers to inputs, scoped to a Set or a reusable Scope.
#[pyclass(frozen, module = "icosa")]
pub(super) struct Demand(rs::algebra::Demand, Spaces);

#[pymethods]
impl Demand {
    fn __repr__(&self) -> String {
        format!("Demand(spaces={})", self.1.len())
    }

    #[new]
    fn new(py: Python<'_>, domain: Domain, reads: &Relation) -> PyResult<Self> {
        detached(py, || match domain {
            Domain::Points(set) => {
                let set = &set.get().0;
                Ok(Self(rs::algebra::Demand::new(set, &reads.0)?, set.spaces().cloned().collect()))
            }
            Domain::Prepared(scope) => {
                let Scope(scope, spaces) = scope.get();
                Ok(Self(rs::algebra::Demand::from_scope(scope, &reads.0)?, spaces.clone()))
            }
        })
    }

    /// Follow reads from seeds. A cycle that exhausts its local budget keeps its entire domain.
    #[pyo3(signature=(seeds, *, budget=65_536))]
    fn solve(&self, py: Python<'_>, seeds: &Set, budget: usize) -> PyResult<DemandResult> {
        searching(py, || self.0.solve(&seeds.0, budget))
            .map(|result| DemandResult(result, self.1.clone(), PyOnceLock::new()))
    }
}

/// Required points and their precision. A conservative result can include extra points.
#[pyclass(frozen, module = "icosa")]
pub(super) struct DemandResult(pub(super) rs::algebra::DemandResult, Spaces, PyOnceLock<Py<Set>>);

#[pymethods]
impl DemandResult {
    /// Plot demanded points and precision, optionally over the original domain.
    #[pyo3(signature=(params=None, *, domain=None, sweep=None, limit=128, **named))]
    fn plot(
        &self,
        py: Python<'_>,
        params: Option<Values>,
        domain: Option<&Set>,
        sweep: Option<figure::Sweep<'_>>,
        limit: usize,
        named: Option<&Bound<'_, PyDict>>,
    ) -> PyResult<figure::Figure> {
        let known = declared(
            std::iter::once(self.0.points())
                .chain(domain.map(|d| &d.0))
                .map(|set| set.parameters()),
        );
        let params = bindings(params, named, Some(&known))?;
        figure::render(py, params, sweep, limit, |p| {
            icosa_plot::demand(&self.0, domain.map(|d| &d.0), p, limit)
        })
    }

    /// The required points and any conservative extras.
    #[getter]
    fn points(&self, py: Python<'_>) -> PyResult<Py<Set>> {
        let set = self.2.get_or_try_init(py, || Py::new(py, Set(self.0.points().clone())))?;
        Ok(set.clone_ref(py))
    }

    /// Whether every point is required.
    #[getter]
    fn is_exact(&self) -> bool {
        self.0.is_exact()
    }

    /// Precision on one space. Pass (name, arity) when a name has multiple arities.
    fn status(&self, py: Python<'_>, space: SpaceKey) -> PyResult<&'static str> {
        let space = space.resolve(&self.1)?;
        Ok(match detached(py, || self.0.status(space))? {
            rs::algebra::DemandStatus::Exact => "exact",
            rs::algebra::DemandStatus::Empty => "empty",
            rs::algebra::DemandStatus::Cover => "cover",
            rs::algebra::DemandStatus::Unknown => "unknown",
        })
    }

    /// Widen to the demanded coordinate ranges. Protected (space, axis) pairs keep declared bounds.
    #[pyo3(signature=(*, protected=None))]
    fn boxed(&self, py: Python<'_>, protected: Option<Vec<(SpaceKey, usize)>>) -> PyResult<Set> {
        let mut axes = BTreeSet::new();
        for (space, axis) in protected.into_iter().flatten() {
            let space = space.resolve(&self.1)?;
            if axis >= space.arity() {
                return Err(PyValueError::new_err(format!(
                    "axis {axis} outside tuple {}",
                    space.name()
                )));
            }
            axes.insert((space, axis));
        }
        detached(py, || self.0.boxed(|s, i| axes.contains(&(s, i)))).map(Set)
    }

    /// Restore domains as needed for physical reads. Candidates default to the demanded points.
    #[pyo3(signature=(physical_reads, *, candidates=None))]
    fn validate(
        &self,
        py: Python<'_>,
        physical_reads: &Relation,
        candidates: Option<&Set>,
    ) -> PyResult<Set> {
        let points = candidates.map_or_else(|| self.0.points(), |s| &s.0);
        detached(py, || self.0.validate(points, &physical_reads.0)).map(Set)
    }

    fn __repr__(&self) -> String {
        format!(
            "DemandResult(is_exact={}, pieces={})",
            if self.is_exact() { "True" } else { "False" },
            self.0.points().piece_count()
        )
    }
}
