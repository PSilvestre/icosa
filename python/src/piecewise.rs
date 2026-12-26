//! Exact integer functions on named tuples.
use crate::{Int, Point, Relation, Set, Values, bindings, event, point, request::searching};
use engine as rs;
use pyo3::{prelude::*, types::PyDict};

/// A partial integer function with a single-valued relation as its graph.
#[pyclass(frozen, module = "icosa")]
pub(crate) struct Piecewise(rs::algebra::Piecewise);

/// A piecewise function prepared for repeated point queries.
#[pyclass(frozen, module = "icosa")]
pub(crate) struct PreparedPiecewise {
    inner: rs::algebra::PreparedPiecewise,
    parameters: Vec<rs::Name>,
}

#[pymethods]
impl Piecewise {
    #[new]
    fn new(py: Python<'_>, graph: &Relation) -> PyResult<Self> {
        searching(py, || rs::algebra::Piecewise::try_from(graph.0.clone())).map(Self)
    }

    /// The exact input-output relation.
    #[getter]
    fn graph(&self) -> Relation {
        Relation(self.0.graph().clone())
    }

    /// Compile explicit expressions and keep implicit branches for exact evaluation.
    fn prepare(&self, py: Python<'_>) -> PyResult<PreparedPiecewise> {
        Ok(PreparedPiecewise {
            inner: searching(py, || self.0.prepare())?,
            parameters: self.0.graph().parameters().to_vec(),
        })
    }

    /// Apply the function to a flat (name, coordinates) tuple, or return None outside its domain.
    #[pyo3(signature=(input, params=None, **named))]
    fn evaluate(
        &self,
        py: Python<'_>,
        input: (String, Vec<Int>),
        params: Option<Values>,
        named: Option<&Bound<'_, PyDict>>,
    ) -> PyResult<Option<Point>> {
        let p = event(input)?;
        let fixed = bindings(params, named, Some(self.0.graph().parameters()))?;
        Ok(searching(py, || self.0.evaluate(&p, &fixed))?.as_ref().map(point))
    }

    /// Apply the next function to the output of this one.
    fn then(&self, py: Python<'_>, next: &Self) -> PyResult<Self> {
        searching(py, || self.0.then(&next.0)).map(Self)
    }

    /// Keep inputs in the given set.
    fn restrict(&self, py: Python<'_>, domain: &Set) -> PyResult<Self> {
        searching(py, || self.0.restrict(&domain.0)).map(Self)
    }

    /// Lexicographically smaller output on matching input and output spaces.
    fn min(&self, py: Python<'_>, other: &Self) -> PyResult<Self> {
        searching(py, || self.0.min(&other.0)).map(Self)
    }

    /// Lexicographically larger output on matching input and output spaces.
    fn max(&self, py: Python<'_>, other: &Self) -> PyResult<Self> {
        searching(py, || self.0.max(&other.0)).map(Self)
    }

    fn __add__(&self, py: Python<'_>, other: &Self) -> PyResult<Self> {
        searching(py, || self.0.add(&other.0)).map(Self)
    }

    fn __sub__(&self, py: Python<'_>, other: &Self) -> PyResult<Self> {
        searching(py, || self.0.sub(&other.0)).map(Self)
    }

    fn __mul__(&self, py: Python<'_>, factor: Int) -> PyResult<Self> {
        searching(py, || self.0.scale(factor.clone())).map(Self)
    }

    fn __rmul__(&self, py: Python<'_>, factor: Int) -> PyResult<Self> {
        self.__mul__(py, factor)
    }
}

#[pymethods]
impl PreparedPiecewise {
    /// Apply the prepared function to a flat (name, coordinates) tuple.
    #[pyo3(signature=(input, params=None, **named))]
    fn evaluate(
        &self,
        py: Python<'_>,
        input: (String, Vec<Int>),
        params: Option<Values>,
        named: Option<&Bound<'_, PyDict>>,
    ) -> PyResult<Option<Point>> {
        let p = event(input)?;
        let fixed = bindings(params, named, Some(&self.parameters))?;
        Ok(searching(py, || self.inner.evaluate(&p, &fixed))?.as_ref().map(point))
    }
}
