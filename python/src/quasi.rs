//! Guarded rational arithmetic, evaluated over the original space signatures.
use crate::{
    Int, PiecewisePolynomial, Set, Values, bindings,
    inspection::{fraction, signature},
    request::{detached, searching},
    values,
};
use engine as rs;
use pyo3::{exceptions::PyValueError, prelude::*, types::PyDict};
use std::collections::BTreeMap;

fn point(
    py: Python<'_>,
    domain: &rs::Set,
    coordinates: Vec<Int>,
    space: Option<&Bound<'_, PyAny>>,
) -> PyResult<rs::Point> {
    let mut found = None;
    for key in domain.spaces() {
        if let Some(wanted) = space
            && !signature(py, key)?.bind(py).eq(wanted)?
        {
            continue;
        }
        if key.arity() != coordinates.len() {
            continue;
        }
        if found.replace(key).is_some() {
            return Err(PyValueError::new_err("specify the space signature"));
        }
    }
    let space = found.ok_or_else(|| PyValueError::new_err("unknown space or coordinate arity"))?;
    Ok(rs::Point {
        space: space.clone(),
        coordinates: coordinates.into_iter().map(Into::into).collect(),
    })
}

/// The value of every declared parameter. Other entries of the mapping are ignored.
fn fixed(
    domain: &rs::Set,
    params: Option<Values>,
    named: Option<&Bound<'_, PyDict>>,
) -> PyResult<rs::Values> {
    let mut fixed = bindings(params, named, Some(domain.parameters()))?;
    fixed.retain(|name, _| domain.parameters().contains(name));
    if let Some(missing) = domain.parameters().iter().find(|name| !fixed.contains_key(name)) {
        return Err(PyValueError::new_err(format!("missing parameter {missing}")));
    }
    Ok(fixed)
}

macro_rules! guarded {
    ($(#[$doc:meta])* $name:ident, $($op:item),*) => {
        $(#[$doc])*
        #[pyclass(frozen, module = "icosa")]
        pub(crate) struct $name(rs::algebra::$name);

        #[pymethods]
        impl $name {
            fn __repr__(&self) -> String {
                format!(concat!(stringify!($name), "({:#})"), self.0.domain())
            }

            /// The points with a value.
            #[getter]
            fn domain(&self) -> Set {
                Set(self.0.domain().clone())
            }

            /// Keep the values on the points of `domain`.
            fn restrict(&self, py: Python<'_>, domain: &Set) -> PyResult<Self> {
                detached(py, || self.0.restrict(&domain.0)).map(Self)
            }

            /// The value at one point, or None outside the domain. `space` selects between
            /// spaces of equal arity.
            #[pyo3(signature=(coordinates, params=None, *, space=None, **named))]
            fn evaluate(
                &self,
                py: Python<'_>,
                coordinates: Vec<Int>,
                params: Option<Values>,
                space: Option<&Bound<'_, PyAny>>,
                named: Option<&Bound<'_, PyDict>>,
            ) -> PyResult<Option<Py<PyAny>>> {
                let fixed = fixed(self.0.domain(), params, named)?;
                if self.0.domain().spaces().len() == 0 {
                    return Ok(None);
                }
                let at = point(py, self.0.domain(), coordinates, space)?;
                let value = detached(py, || self.0.evaluate(&at, &fixed))?;
                value.as_ref().map(|q| fraction(py, q)).transpose()
            }

            /// The least value at one binding, or None on an empty domain.
            #[pyo3(signature=(params=None, *, limit=10_000, **named))]
            fn minimum(
                &self,
                py: Python<'_>,
                params: Option<Values>,
                limit: usize,
                named: Option<&Bound<'_, PyDict>>,
            ) -> PyResult<Option<Py<PyAny>>> {
                let fixed = fixed(self.0.domain(), params, named)?;
                let value = searching(py, || self.0.minimum(&fixed, limit))?;
                value.as_ref().map(|q| fraction(py, q)).transpose()
            }

            /// The greatest value at one binding, or None on an empty domain.
            #[pyo3(signature=(params=None, *, limit=10_000, **named))]
            fn maximum(
                &self,
                py: Python<'_>,
                params: Option<Values>,
                limit: usize,
                named: Option<&Bound<'_, PyDict>>,
            ) -> PyResult<Option<Py<PyAny>>> {
                let fixed = fixed(self.0.domain(), params, named)?;
                let value = searching(py, || self.0.maximum(&fixed, limit))?;
                value.as_ref().map(|q| fraction(py, q)).transpose()
            }

            $($op)*
        }
    }
}

guarded!(
    /// A polynomial of floors with rational coefficients on a set.
    QuasiPolynomial,
    /// The value numerator / denominator on every point.
    #[staticmethod]
    #[pyo3(signature=(domain, numerator, denominator=Int::from(1)), text_signature="(domain, numerator, denominator=1)")]
    fn constant(py: Python<'_>, domain: &Set, numerator: Int, denominator: Int) -> PyResult<Self> {
        if denominator == Int::from(0) {
            return Err(PyValueError::new_err("zero denominator"));
        }
        let c = rs::optimization::Rational::new(numerator.into(), denominator.into());
        detached(py, || rs::algebra::QuasiPolynomial::constant(&domain.0, c)).map(Self)
    },
    /// floor((axes · point + params · parameters + constant) / divisor).
    #[staticmethod]
    #[pyo3(signature=(domain, *, axes=None, params=None, constant=Int::from(0), divisor=Int::from(1)), text_signature="(domain, *, axes=None, params=None, constant=0, divisor=1)")]
    fn floor(
        py: Python<'_>,
        domain: &Set,
        axes: Option<BTreeMap<usize, Int>>,
        params: Option<Values>,
        constant: Int,
        divisor: Int,
    ) -> PyResult<Self> {
        let mut f = rs::algebra::LinearForm { constant: constant.into(), terms: Vec::new() };
        for (name, k) in values(params) {
            let i = domain
                .0
                .parameters()
                .iter()
                .position(|p| *p == name)
                .ok_or_else(|| PyValueError::new_err("unknown parameter"))?;
            f.terms.push((rs::algebra::Dim::Param(i), k));
        }
        f.terms.extend(
            axes.into_iter().flatten().map(|(i, k)| (rs::algebra::Dim::Input(i), k.into())),
        );
        detached(py, || rs::algebra::QuasiPolynomial::floor(&domain.0, &f, divisor.into()))
            .map(Self)
    },
    /// The same function of the parameters, on the point `[]`.
    #[staticmethod]
    fn from_count(py: Python<'_>, count: &PiecewisePolynomial) -> PyResult<Self> {
        detached(py, || rs::algebra::QuasiPolynomial::from_count(&count.inner)).map(Self)
    },
    fn __add__(&self, py: Python<'_>, other: &Self) -> PyResult<Self> {
        detached(py, || self.0.add(&other.0)).map(Self)
    },
    fn __sub__(&self, py: Python<'_>, other: &Self) -> PyResult<Self> {
        detached(py, || self.0.sub(&other.0)).map(Self)
    },
    fn __mul__(&self, py: Python<'_>, other: &Self) -> PyResult<Self> {
        detached(py, || self.0.mul(&other.0)).map(Self)
    },
    fn __pow__(
        &self,
        py: Python<'_>,
        exponent: u32,
        modulo: Option<&Bound<'_, PyAny>>,
    ) -> PyResult<Self> {
        if modulo.is_some() {
            return Err(PyValueError::new_err("modular powers are unsupported"));
        }
        detached(py, || self.0.pow(exponent)).map(Self)
    },
    /// Join two functions with disjoint domains.
    fn union(&self, py: Python<'_>, other: &Self) -> PyResult<Self> {
        detached(py, || self.0.union(&other.0)).map(Self)
    },
    /// Give the other points of `domain` the value zero.
    fn extend_zero(&self, py: Python<'_>, domain: &Set) -> PyResult<Self> {
        detached(py, || self.0.extend_zero(&domain.0)).map(Self)
    }
);

guarded!(
    /// The least or greatest of several quasipolynomials on a set.
    QuasiFold,
    /// The least value at each point.
    #[staticmethod]
    fn min(py: Python<'_>, items: Vec<Py<QuasiPolynomial>>) -> PyResult<Self> {
        detached(py, || {
            rs::algebra::QuasiFold::min(
                &items.iter().map(|v| v.get().0.clone()).collect::<Vec<_>>(),
            )
        })
        .map(Self)
    },
    /// The greatest value at each point.
    #[staticmethod]
    fn max(py: Python<'_>, items: Vec<Py<QuasiPolynomial>>) -> PyResult<Self> {
        detached(py, || {
            rs::algebra::QuasiFold::max(
                &items.iter().map(|v| v.get().0.clone()).collect::<Vec<_>>(),
            )
        })
        .map(Self)
    },
    /// Fold in the values of `other`.
    fn combine(&self, py: Python<'_>, other: &Self) -> PyResult<Self> {
        detached(py, || self.0.combine(&other.0)).map(Self)
    }
);
