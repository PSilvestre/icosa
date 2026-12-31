//! Requests about generated loops.
use crate::{Relation, Set, Values, values};
use engine as rs;
use pyo3::{exceptions::PyValueError, prelude::*};

/// Selects loops of a schedule. It never cuts a loop.
#[pyclass(frozen, module = "icosa")]
pub(crate) struct Loops(rs::schedule::Loops);

#[pymethods]
impl Loops {
    fn __repr__(&self) -> String {
        format!("Loops({})", self.0)
    }

    /// Every loop.
    #[staticmethod]
    fn all() -> Self {
        Self(rs::schedule::Loops::all())
    }

    /// The loops at one level of the schedule.
    #[staticmethod]
    fn at(level: usize) -> Self {
        Self(rs::schedule::Loops::at(level))
    }

    /// The loops `offset` levels after a mark of the schedule, inside the mark.
    #[staticmethod]
    #[pyo3(signature=(name, offset=0))]
    fn marked(name: &str, offset: usize) -> Self {
        Self(rs::schedule::Loops::marked(name, offset))
    }

    /// Only the loops that lie wholly in the region.
    fn within(&self, region: &Set) -> Self {
        Self(self.0.clone().within(region.0.clone()))
    }
}

/// What becomes of a loop.
#[pyclass(frozen, eq, module = "icosa")]
#[derive(PartialEq)]
pub(crate) struct Form(rs::schedule::Form);

#[pymethods]
impl Form {
    fn __repr__(&self) -> String {
        match self.0 {
            rs::schedule::Form::Whole => "Form.whole()".into(),
            rs::schedule::Form::Separate => "Form.separate()".into(),
            rs::schedule::Form::Unroll { by, aligned: false } => format!("Form.unroll({by})"),
            rs::schedule::Form::Unroll { by, .. } => format!("Form.unroll({by}, aligned=True)"),
            rs::schedule::Form::Flat => "Form.flat()".into(),
            rs::schedule::Form::Mark(name) => format!("Form.mark({:?})", name.to_string()),
        }
    }

    /// One loop, with tests where statements need them.
    #[staticmethod]
    fn whole() -> Self {
        Self(rs::schedule::Form::Whole)
    }

    /// Cut the loop wherever a statement starts or stops.
    #[staticmethod]
    fn separate() -> Self {
        Self(rs::schedule::Form::Separate)
    }

    /// Run blocks of `by` iterations with one copy of the body for each, and the rest in loops.
    /// Aligned blocks start at multiples of `by`.
    #[staticmethod]
    #[pyo3(signature=(by, *, aligned=false))]
    fn unroll(by: u32, aligned: bool) -> Self {
        Self(rs::schedule::Form::Unroll { by, aligned })
    }

    /// Run the body for each iteration without a loop.
    #[staticmethod]
    fn flat() -> Self {
        Self(rs::schedule::Form::Flat)
    }

    /// Put a mark around each loop.
    #[staticmethod]
    fn mark(name: &str) -> Self {
        Self(rs::schedule::Form::Mark(name.into()))
    }
}

/// Requests about the loops of a schedule. They never change the order of the instances. Each
/// method returns a new shape.
#[pyclass(frozen, module = "icosa")]
pub(crate) struct Shape(rs::schedule::Shape);

#[pymethods]
impl Shape {
    #[new]
    fn new() -> Self {
        Self(rs::schedule::Shape::default())
    }

    /// Give the loops of a region their own nodes. A region holds instances, or values of the
    /// first levels in one tuple without a name.
    fn cut(&self, region: &Set) -> Self {
        Self(self.0.clone().cut(region.0.clone()))
    }

    /// Request a form. The last one of each kind wins: separation, copies and marks.
    fn form(&self, loops: &Loops, form: &Form) -> Self {
        Self(self.0.clone().form(loops.0.clone(), form.0))
    }

    /// Prove a property of the finished loops, or fail with an example. "fixed" means one number
    /// of iterations for every run. "plain" means that nothing inside depends on a test.
    fn need(&self, loops: &Loops, need: &str) -> PyResult<Self> {
        let need = match need {
            "fixed" => rs::schedule::Need::Fixed,
            "plain" => rs::schedule::Need::Plain,
            _ => return Err(PyValueError::new_err("need must be \"fixed\" or \"plain\"")),
        };
        Ok(Self(self.0.clone().need(loops.0.clone(), need)))
    }

    /// Give each call or mark the value of a relation there.
    fn index(&self, name: &str, relation: &Relation) -> Self {
        Self(self.0.clone().index(name, relation.0.clone()))
    }
}

/// Facts about the parameters: a set without coordinates, or fixed values.
#[derive(FromPyObject)]
pub(super) enum Facts {
    Set(Py<Set>),
    Fixed(Values),
}

/// The loops of `schedule` for these facts and requests.
pub(super) fn lowered(
    py: Python<'_>,
    schedule: &rs::Schedule,
    context: Option<Facts>,
    shape: Option<&Shape>,
) -> PyResult<Vec<rs::schedule::LoopNode>> {
    let context = match context {
        None => rs::Set::universe(),
        Some(Facts::Set(set)) => set.get().0.clone(),
        Some(Facts::Fixed(fixed)) => rs::Set::from(&values(Some(fixed))),
    };
    let shape = shape.map(|shape| shape.0.clone()).unwrap_or_default();
    crate::request::searching(py, || schedule.lower(&context, &shape))
}
