//! Operations on paths in a checked schedule.
use super::{super::Dependences, Edit, Schedule};
use crate::{
    Relation, Set, detached,
    inspection::{Tuple, tuple},
};
use engine::Rewrite as Op;
use pyo3::{prelude::*, types::PyTuple};

#[pyclass(frozen, module = "icosa")]
pub(crate) struct Rewrite(pub(super) Op);

#[pymethods]
impl Rewrite {
    #[staticmethod]
    fn legacy(edit: &Edit) -> Self {
        Self(Op::Legacy(edit.0.clone()))
    }
    #[staticmethod]
    fn split_band(path: Vec<usize>, band: usize, at: usize) -> Self {
        Self(Op::SplitBand { path, band, at })
    }
    #[staticmethod]
    fn merge_bands(path: Vec<usize>, band: usize) -> Self {
        Self(Op::MergeBands { path, band })
    }
    #[staticmethod]
    fn tile_band(path: Vec<usize>, band: usize, sizes: Vec<u32>) -> Self {
        Self(Op::TileBand { path, band, sizes })
    }
    #[staticmethod]
    fn branch(path: Vec<usize>, unordered: bool) -> Self {
        Self(Op::Branch { path, unordered })
    }
    #[staticmethod]
    fn reorder(path: Vec<usize>, children: Vec<usize>) -> Self {
        Self(Op::Reorder { path, children })
    }
    #[staticmethod]
    fn graft(source: Vec<usize>, target: Vec<usize>, after: bool) -> Self {
        Self(Op::Graft { source, target, after })
    }
    #[staticmethod]
    fn splice(path: Vec<usize>) -> Self {
        Self(Op::Splice { path })
    }
    #[staticmethod]
    fn replace(path: Vec<usize>, subtree: &Schedule) -> Self {
        Self(Op::Replace { path, subtree: Box::new(subtree.0.clone()) })
    }
    #[staticmethod]
    fn guard(path: Vec<usize>, condition: &Set) -> Self {
        Self(Op::Guard { path, condition: condition.0.clone() })
    }
    #[staticmethod]
    fn context(condition: &Set) -> Self {
        Self(Op::Context { condition: condition.0.clone() })
    }
    #[staticmethod]
    fn expand(candidate: &Schedule, contraction: &Relation, effects: &Dependences) -> Self {
        Self(Op::Expand {
            candidate: Box::new(candidate.0.clone()),
            contraction: contraction.0.clone(),
            effects: Box::new(effects.0.clone()),
        })
    }
    #[staticmethod]
    fn extend(
        candidate: &Schedule,
        placement: &Relation,
        depth: usize,
        effects: &Dependences,
    ) -> Self {
        Self(Op::Extend {
            candidate: Box::new(candidate.0.clone()),
            placement: placement.0.clone(),
            depth,
            effects: Box::new(effects.0.clone()),
        })
    }
}

#[pyclass(frozen, get_all, module = "icosa")]
pub(crate) struct ScheduleGroup {
    path: Tuple,
    filter: Py<Set>,
    branch: Option<&'static str>,
    entries: Tuple,
    bands: Tuple,
    marks: Tuple,
    anchors: Tuple,
}

pub(super) fn groups(py: Python<'_>, schedule: &engine::Schedule) -> PyResult<Tuple> {
    let mut bands = detached(py, || schedule.bands())?;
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
                    bands.iter().filter(|b| b.path == path).map(|b| {
                        Ok((
                            b.levels.start,
                            b.levels.end,
                            b.permutable,
                            PyTuple::new(py, &b.coincident)?,
                        ))
                    }),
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
