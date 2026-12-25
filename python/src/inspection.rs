//! Immutable snapshots of spaces, constraints and rational coordinates.
use crate::{Int, Set, Values, big, bindings, request::detached};
use engine as rs;
use pyo3::{
    IntoPyObjectExt,
    prelude::*,
    types::{PyDict, PyTuple},
};
use rs::runtime::{Work, charge};

pub(crate) type Tuple = Py<PyTuple>;

pub(crate) fn tuple<'py, T: IntoPyObject<'py>>(
    py: Python<'py>,
    items: impl Iterator<Item = PyResult<T>>,
) -> PyResult<Tuple> {
    PyTuple::new(py, items.collect::<PyResult<Vec<_>>>()?).map(Bound::unbind)
}

pub(crate) fn signature(py: Python<'_>, s: &rs::Space) -> PyResult<Tuple> {
    let name = s.name().to_string();
    if *s == rs::Space::PARAMETERS {
        return Ok(("parameters",).into_pyobject(py)?.unbind());
    }
    if let Some((a, b)) = s.parts() {
        return Ok(("pair", name, signature(py, a)?, signature(py, b)?)
            .into_pyobject(py)?
            .unbind());
    }
    Ok(("tuple", name, s.arity()).into_pyobject(py)?.unbind())
}

pub(crate) trait Snapshot: rs::algebra::Key {
    fn key(&self, py: Python<'_>) -> PyResult<Tuple>;
}

impl Snapshot for rs::Space {
    fn key(&self, py: Python<'_>) -> PyResult<Tuple> {
        signature(py, self)
    }
}
impl Snapshot for (rs::Space, rs::Space) {
    fn key(&self, py: Python<'_>) -> PyResult<Tuple> {
        Ok((signature(py, &self.0)?, signature(py, &self.1)?).into_pyobject(py)?.unbind())
    }
}

fn term((column, k): (rs::algebra::Dim, &rs::Int)) -> (&'static str, usize, Int) {
    let (kind, i) = match column {
        rs::algebra::Dim::Param(i) => ("param", i),
        rs::algebra::Dim::Input(i) => ("input", i),
        rs::algebra::Dim::Output(i) => ("output", i),
        rs::algebra::Dim::Local(i) => ("local", i),
    };
    (kind, i, big(k))
}

fn linear(py: Python<'_>, f: &rs::algebra::LinearForm) -> PyResult<(Int, Tuple)> {
    Ok((big(&f.constant), PyTuple::new(py, f.terms.iter().map(|(d, k)| term((*d, k))))?.unbind()))
}

pub(crate) fn predicate(test: &rs::algebra::Test) -> (&'static str, Option<Int>) {
    use rs::algebra::Test::*;
    match test {
        Nonnegative => ("ge", None),
        Equal => ("eq", None),
        Unequal => ("ne", None),
        Divisible(d, positive) => (if *positive { "divisible" } else { "excluded" }, Some(big(d))),
    }
}

pub(crate) fn pieces<K: Snapshot>(
    py: Python<'_>,
    domain: &rs::algebra::Union<K>,
) -> PyResult<Tuple> {
    let params = PyTuple::new(py, domain.parameters().iter().map(ToString::to_string))?;
    let snapshot = detached(py, || {
        let views = domain.basic_views();
        let export = |view: rs::algebra::BasicView<'_>| {
            let rows = view.locals().len() + view.constraints().count();
            charge(Work::MatrixExport, rows.div_ceil(256).max(1))?;
            Ok(view.into_piece())
        };
        views
            .map(|(key, views)| Ok((key, views.map(export).collect::<rs::Result<Vec<_>>>()?)))
            .collect::<rs::Result<Vec<_>>>()
    })?;
    tuple(
        py,
        snapshot.into_iter().map(|(key, rows)| {
            let pieces = tuple(
                py,
                rows.iter().map(|row| {
                    let locals = tuple(
                        py,
                        row.locals.iter().map(|entry| {
                            entry.as_ref().map(|(n, d)| Ok((linear(py, n)?, big(d)))).transpose()
                        }),
                    )?;
                    let constraints = tuple(
                        py,
                        row.constraints.iter().map(|(form, test)| {
                            let (op, d) = predicate(test);
                            Ok((op, d, linear(py, form)?))
                        }),
                    )?;
                    Ok((locals, constraints))
                }),
            )?;
            Ok((key.key(py)?, params.clone(), pieces))
        }),
    )
}

pub(crate) fn fraction(py: Python<'_>, q: &rs::optimization::Rational) -> PyResult<Py<PyAny>> {
    py.import("fractions")?
        .getattr("Fraction")?
        .call1((big(q.numer()), big(q.denom())))
        .map(Bound::unbind)
}

/// A vertex of a rational relaxation, as a function of the parameters.
#[pyclass(frozen, module = "icosa")]
pub(crate) struct ParametricVertex(pub(crate) rs::algebra::ParametricVertex);

#[pymethods]
impl ParametricVertex {
    fn __repr__(&self) -> String {
        format!("ParametricVertex(domain={:#})", self.0.domain)
    }

    /// The signature of the tuple space.
    #[getter]
    fn space(&self, py: Python<'_>) -> PyResult<Tuple> {
        let domain = self.0.domain.spaces().next().expect("vertex domain");
        let space =
            rs::Space::tuple(domain.name(), self.0.coordinates().0.len()).expect("original arity");
        signature(py, &space)
    }
    /// The bindings where the vertex exists.
    #[getter]
    fn domain(&self) -> Set {
        Set(self.0.domain.clone())
    }
    /// Each coordinate times the denominator, as (constant, parameter terms).
    #[getter]
    fn numerators(&self, py: Python<'_>) -> PyResult<Tuple> {
        tuple(
            py,
            self.0.coordinates().0.iter().map(|f| {
                Ok((
                    big(f.intercept()),
                    tuple(py, f.parameters().map(|(n, k)| Ok((n.to_string(), big(k)))))?,
                ))
            }),
        )
    }
    /// The common denominator of the coordinates.
    #[getter]
    fn denominator(&self) -> Int {
        big(self.0.coordinates().1)
    }
    /// The coordinates at one binding, or None outside the domain.
    #[pyo3(signature=(params=None, **named))]
    fn evaluate(
        &self,
        py: Python<'_>,
        params: Option<Values>,
        named: Option<&Bound<'_, PyDict>>,
    ) -> PyResult<Option<Tuple>> {
        let fixed = bindings(params, named, Some(self.0.domain.parameters()))?;
        detached(py, || self.0.evaluate(&fixed))?
            .map(|xs| tuple(py, xs.iter().map(|q| fraction(py, q))))
            .transpose()
    }
}

pub(crate) fn strides(py: Python<'_>, domain: &rs::Set, axis: usize) -> PyResult<Tuple> {
    let result = detached(py, || domain.stride(axis))?;
    tuple(
        py,
        result.iter().map(|(space, value)| {
            let result = match value {
                rs::algebra::Stride::Empty => py.None(),
                rs::algebra::Stride::Fixed(x) => ("fixed", big(x)).into_py_any(py)?,
                rs::algebra::Stride::Periodic { step, offset } => {
                    ("periodic", big(step), big(offset)).into_py_any(py)?
                }
            };
            Ok((signature(py, space)?, result))
        }),
    )
}

pub(crate) fn fibers(
    py: Python<'_>,
    domain: &rs::Set,
    axis: usize,
    keep: &[usize],
) -> PyResult<Tuple> {
    let result = detached(py, || domain.fiber_stride(axis, keep))?;
    tuple(
        py,
        result.into_iter().map(|(space, value)| {
            let record = value
                .map(|v| -> PyResult<_> {
                    Ok((
                        Set(v.support),
                        linear(py, &v.numerator)?,
                        big(&v.denominator),
                        big(&v.step),
                    ))
                })
                .transpose()?;
            Ok((signature(py, &space)?, record))
        }),
    )
}
