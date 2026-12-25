//! Operations on paths in a checked schedule.
use super::{Band, Edit, Schedule};
use crate::{
    Relation, Set,
    inspection::{Tuple, tuple},
    request::{detached, searching},
};
use engine::schedule::Rewrite as Op;
use pyo3::{prelude::*, types::PyTuple};

/// One change at a path of a schedule. A path lists child numbers from the root.
#[pyclass(frozen, from_py_object, module = "icosa")]
#[derive(Clone)]
pub(crate) struct Rewrite(pub(crate) Op);

#[pymethods]
impl Rewrite {
    fn __repr__(&self) -> String {
        let text = format!("{:?}", self.0);
        let kind = text.split([' ', '(']).next().unwrap_or_default();
        format!("Rewrite({kind})")
    }

    /// Apply an edit of whole groups.
    #[staticmethod]
    fn group(edit: &Edit) -> Self {
        Self(Op::Group(edit.0.clone()))
    }
    /// Divide a band after its first `at` levels.
    #[staticmethod]
    fn split_band(path: Vec<usize>, band: usize, at: usize) -> Self {
        Self(Op::SplitBand { path, band, at })
    }
    /// Join a band with the next one.
    #[staticmethod]
    fn merge_bands(path: Vec<usize>, band: usize) -> Self {
        Self(Op::MergeBands { path, band })
    }
    /// Insert outer tile levels in one band.
    #[staticmethod]
    fn tile_band(path: Vec<usize>, band: usize, sizes: Vec<u32>) -> Self {
        Self(Op::TileBand { path, band, sizes })
    }
    /// Make the fork a set or a sequence.
    #[staticmethod]
    fn branch(path: Vec<usize>, unordered: bool) -> Self {
        Self(Op::Branch { path, unordered })
    }
    /// List each old child number once, in its new position.
    #[staticmethod]
    fn reorder(path: Vec<usize>, children: Vec<usize>) -> Self {
        Self(Op::Reorder { path, children })
    }
    /// Cut a child and insert it before or after another one.
    #[staticmethod]
    fn graft(source: Vec<usize>, target: Vec<usize>, after: bool) -> Self {
        Self(Op::Graft { source, target, after })
    }
    /// Remove the fork below a group and fuse its children.
    #[staticmethod]
    fn splice(path: Vec<usize>) -> Self {
        Self(Op::Splice { path })
    }
    /// Replace the levels below a path with a schedule of the same instances.
    #[staticmethod]
    fn replace(path: Vec<usize>, subtree: &Schedule) -> Self {
        Self(Op::Replace { path, subtree: Box::new(subtree.0.clone()) })
    }
    /// Prove a condition on the anonymous prefix tuple at the start of a group.
    #[staticmethod]
    fn guard(path: Vec<usize>, condition: &Set) -> Self {
        Self(Op::Guard { path, condition: condition.0.clone() })
    }
    /// Prove a parameter condition for the whole domain.
    #[staticmethod]
    fn context(condition: &Set) -> Self {
        Self(Op::Context { condition: condition.0.clone() })
    }
}

/// One node of the schedule tree and its instances.
#[pyclass(frozen, get_all, module = "icosa")]
pub(crate) struct ScheduleGroup {
    /// Child numbers from the root.
    path: Tuple,
    /// The instances that reach this node.
    filter: Py<Set>,
    /// "set" or "sequence" for a fork, or None.
    branch: Option<&'static str>,
    /// (level map, fork depths, level count, unordered flags) of each entry that ends here.
    entries: Tuple,
    /// The bands at this path, from the outermost.
    bands: Tuple,
    /// (depth, name) of each mark.
    marks: Tuple,
    /// (depth, options, prefix map) of each anchor.
    anchors: Tuple,
}

#[pymethods]
impl ScheduleGroup {
    fn __repr__(&self, py: Python<'_>) -> PyResult<String> {
        Ok(format!("ScheduleGroup(path={})", self.path.bind(py).repr()?))
    }
}

pub(super) fn groups(py: Python<'_>, schedule: &engine::Schedule) -> PyResult<Tuple> {
    let mut bands = searching(py, || schedule.bands())?;
    bands.sort_by_key(|b| b.levels.start);
    let notes = schedule.notes();
    tuple(
        py,
        schedule.paths().into_iter().map(|path| {
            let domain = detached(py, || schedule.filter(&path))?;
            let branch = schedule.times().entries().find_map(|e| {
                if !e.path().starts_with(&path) {
                    return None;
                }
                let at = *e.branches().get(path.len())?;
                Some(if e.levels()[at].unordered { "set" } else { "sequence" })
            });
            Ok(ScheduleGroup {
                entries: tuple(
                    py,
                    schedule.times().entries().filter(|e| e.path() == path).map(|e| {
                        let map = detached(py, || e.map())?;
                        Ok((
                            Relation(map),
                            PyTuple::new(py, e.branches())?,
                            e.tail(),
                            PyTuple::new(py, e.levels().iter().map(|level| level.unordered))?,
                        ))
                    }),
                )?,
                filter: Py::new(py, Set(domain))?,
                branch,
                bands: tuple(
                    py,
                    bands.iter().filter(|b| b.path == path).map(|b| Ok(Band(b.clone()))),
                )?,
                marks: tuple(
                    py,
                    notes.marks.iter().filter(|m| m.path == path).map(|m| Ok((m.depth, &m.name))),
                )?,
                anchors: tuple(
                    py,
                    notes.anchors.iter().filter(|a| a.path == path).map(|a| {
                        Ok((a.depth, PyTuple::new(py, &a.options)?, Relation(a.prefix.clone())))
                    }),
                )?,
                path: PyTuple::new(py, path)?.unbind(),
            })
        }),
    )
}
