//! Check additional storage obligations under an already accepted clock.
use crate::{
    Relation, Set,
    diagnostics::OrderWitness,
    request::{detached, searching},
};
use engine as rs;
use pyo3::{exceptions::PyValueError, prelude::*, types::PyDict};
use self_cell::self_cell;
use std::collections::BTreeMap;
use std::sync::Arc;

/// A layout or donation verdict. Only a safe verdict is truthy.
#[pyclass(frozen, get_all, module = "icosa")]
pub(crate) struct StorageCheck {
    /// "safe" or the kind of failure.
    status: &'static str,
    /// One failing pair, if the failure has one.
    witness: Option<Py<OrderWitness>>,
    /// The IDs of eligible cleanups, in caller order.
    cleanups: Vec<usize>,
}

impl StorageCheck {
    fn new(
        py: Python<'_>,
        status: &'static str,
        witness: Option<rs::schedule::OrderWitness>,
        cleanups: Vec<usize>,
    ) -> PyResult<Self> {
        let witness = witness.map(|w| Py::new(py, OrderWitness(w))).transpose()?;
        Ok(Self { status, witness, cleanups })
    }
}

#[pymethods]
impl StorageCheck {
    /// Whether the check passed.
    #[getter]
    fn safe(&self) -> bool {
        self.status == "safe"
    }

    fn __bool__(&self) -> bool {
        self.safe()
    }

    fn __repr__(&self) -> String {
        match &self.witness {
            Some(w) => format!("StorageCheck({}, {})", self.status, w.get().__repr__()),
            None => format!("StorageCheck({}, cleanups={:?})", self.status, self.cleanups),
        }
    }
}

/// An accepted order, given as a map from events to lexicographic times.
#[pyclass(frozen, module = "icosa")]
pub(crate) struct Times(pub(crate) rs::schedule::Times);

#[pymethods]
impl Times {
    fn __repr__(&self) -> String {
        format!("Times(entries={})", self.0.entries().count())
    }

    /// Each unordered fork is (depth, groups of statement names). Different groups stay
    /// unordered if they agree on the first `depth` coordinates of the clock.
    #[new]
    #[pyo3(signature=(clock, *, unordered=None))]
    fn new(
        py: Python<'_>,
        clock: &Relation,
        unordered: Option<Vec<(usize, Vec<Vec<String>>)>>,
    ) -> PyResult<Self> {
        let named = |group: Vec<String>| group.iter().map(|name| rs::Name::text(name)).collect();
        let forks = unordered.into_iter().flatten().map(|(depth, groups)| rs::schedule::Fork {
            depth,
            unordered: true,
            children: groups.into_iter().map(named).collect(),
        });
        let forks = forks.collect::<Vec<_>>();
        detached(py, || rs::schedule::Times::from_maps([&clock.0])?.forked(&forks)).map(Self)
    }

    /// Does every source strictly precede its target for all applicable parameters?
    fn guarantees(&self, py: Python<'_>, required: &Relation) -> PyResult<bool> {
        searching(py, || self.0.guarantees(&required.0))
    }

    /// Return one failing pair or None when strict order holds.
    fn counterexample(
        &self,
        py: Python<'_>,
        required: &Relation,
    ) -> PyResult<Option<OrderWitness>> {
        searching(py, || self.0.counterexample(&required.0)).map(|w| w.map(OrderWitness))
    }

    /// Check cell sharing and report eligible cleanup IDs in caller order.
    fn check_reuse(&self, py: Python<'_>, reuse: &Reuse) -> PyResult<StorageCheck> {
        let check = searching(py, || self.0.check_reuse(&reuse.layout()))?;
        let (status, witness, cleanups) = match check {
            rs::schedule::ReuseCheck::Safe { cleanups } => ("safe", None, cleanups),
            rs::schedule::ReuseCheck::MissingClock => ("missing_clock", None, vec![]),
            rs::schedule::ReuseCheck::UnorderedWrites(w) => ("unordered_writes", Some(w), vec![]),
            rs::schedule::ReuseCheck::ReadConflict(w) => ("read_conflict", Some(w), vec![]),
        };
        StorageCheck::new(py, status, witness, cleanups)
    }
}

/// A write-to-cell layout, reads of writes, optional in-place reads and (id, releases) cleanups.
#[pyclass(frozen, module = "icosa")]
pub(crate) struct Reuse {
    writes: Py<Set>,
    cells: Py<Relation>,
    reads: Py<Relation>,
    in_place: rs::Relation,
    cleanups: Vec<(usize, rs::Relation)>,
}

impl Reuse {
    fn layout(&self) -> rs::schedule::Reuse<'_> {
        rs::schedule::Reuse {
            writes: &self.writes.get().0,
            cells: &self.cells.get().0,
            reads: &self.reads.get().0,
            in_place: &self.in_place,
            cleanups: &self.cleanups,
        }
    }
}

#[pymethods]
impl Reuse {
    fn __repr__(&self) -> String {
        format!("Reuse(cells={:#})", self.cells.get().0)
    }

    #[new]
    #[pyo3(signature=(writes, cells, reads, *, in_place=None, cleanups=None))]
    fn new(
        writes: Py<Set>,
        cells: Py<Relation>,
        reads: Py<Relation>,
        in_place: Option<&Relation>,
        cleanups: Option<Vec<(usize, Py<Relation>)>>,
    ) -> Self {
        Self {
            writes,
            cells,
            reads,
            in_place: in_place.map(|r| r.0.clone()).unwrap_or_default(),
            cleanups: cleanups
                .into_iter()
                .flatten()
                .map(|(id, r)| (id, r.get().0.clone()))
                .collect(),
        }
    }

    /// Derive the strict orders needed for an intended total order of writes per cell.
    fn required_orders(&self, py: Python<'_>, cell_order: &Relation) -> PyResult<Relation> {
        detached(py, || self.layout().required_orders(&cell_order.0)).map(Relation)
    }
}

#[derive(FromPyObject, PartialEq, Eq, PartialOrd, Ord)]
enum Port {
    Name(String),
    Number(usize),
}

type Reads = BTreeMap<Port, Py<Relation>>;
type Index<'a> = rs::schedule::StorageAnalysis<'a, &'a Port>;
type Candidate<'a> = rs::schedule::Donation<'a>;

// The index borrows the frozen relations. Each proof keeps that same
// inventory alive, even when Python drops the original mapping and index.
self_cell!(
    struct Inventory {
        owner: Reads,
        #[covariant]
        dependent: Index,
    }
);

self_cell!(
    struct Proof {
        owner: Arc<Inventory>,
        #[covariant]
        dependent: Candidate,
    }
);

/// Index physical reads by port. Identical read relations on distinct ports still compete.
#[pyclass(frozen, module = "icosa")]
pub(crate) struct StorageAnalysis(Arc<Inventory>);

#[pymethods]
impl StorageAnalysis {
    fn __repr__(&self) -> String {
        format!("StorageAnalysis(ports={})", self.0.borrow_owner().len())
    }

    #[new]
    #[pyo3(signature=(reads, *, versions=None))]
    fn new(py: Python<'_>, reads: &Bound<'_, PyDict>, versions: Option<&Set>) -> PyResult<Self> {
        let ports: Reads = reads.extract()?;
        if ports.len() != reads.len() {
            return Err(PyValueError::new_err("duplicate storage port after conversion"));
        }
        detached(py, || {
            let inventory = Inventory::try_new(ports, |reads| {
                let ports = reads.iter().map(|(id, r)| (id, &r.get().0));
                match versions {
                    Some(v) => rs::schedule::StorageAnalysis::new(&v.0, ports),
                    None => rs::schedule::StorageAnalysis::from_reads(ports),
                }
            })?;
            Ok(Self(Arc::new(inventory)))
        })
    }

    /// Prepare a one-to-one update. An empty, multivalued or noninjective port gives None.
    fn donation(&self, py: Python<'_>, port: Port) -> PyResult<Option<Donation>> {
        detached(py, || {
            let proof = Proof::try_new(self.0.clone(), |inventory| {
                let (id, _) = inventory
                    .borrow_owner()
                    .get_key_value(&port)
                    .ok_or_else(|| Some(rs::Error::Invalid("unknown storage access".into())))?;
                inventory.borrow_dependent().donation(id).map_err(Some)?.ok_or(None)
            });
            match proof {
                Ok(p) => Ok(Some(Donation(p))),
                Err(None) => Ok(None),
                Err(Some(e)) => Err(e),
            }
        })
    }
}

/// Orders that make a selected port the final reader of each version it touches.
#[pyclass(frozen, module = "icosa")]
pub(crate) struct Donation(Proof);

#[pymethods]
impl Donation {
    fn __repr__(&self) -> &'static str {
        "Donation()"
    }

    /// Subtract only explicitly guaranteed pairs. Omitting them returns every obligation.
    #[pyo3(signature=(guaranteed=None))]
    fn required_orders(&self, py: Python<'_>, guaranteed: Option<&Relation>) -> PyResult<Relation> {
        detached(py, || {
            let empty = rs::Relation::default();
            self.0.borrow_dependent().required_orders(guaranteed.map_or(&empty, |g| &g.0))
        })
        .map(Relation)
    }

    /// Verify every obligation under the accepted order, including previously subtracted pairs.
    fn check(&self, py: Python<'_>, order: &Times) -> PyResult<StorageCheck> {
        let check = searching(py, || self.0.borrow_dependent().check(&order.0))?;
        let (status, witness) = match check {
            rs::schedule::DonationCheck::Safe => ("safe", None),
            rs::schedule::DonationCheck::MissingClock => ("missing_clock", None),
            rs::schedule::DonationCheck::Conflict(w) => ("conflict", Some(w)),
        };
        StorageCheck::new(py, status, witness, vec![])
    }
}
