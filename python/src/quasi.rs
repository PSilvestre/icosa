//! Guarded rational arithmetic, evaluated over the original space signatures.
use crate::{
    Int, Polynomial, Set, Values, detached,
    inspection::{fraction, signature},
    values,
};
use engine as rs;
use pyo3::{exceptions::PyValueError, prelude::*};
use std::collections::BTreeMap;

#[pyclass(frozen, module = "icosa")]
pub(crate) struct QuasiPolynomial(rs::QuasiPolynomial);
#[pyclass(frozen, module = "icosa")]
pub(crate) struct QuasiFold(rs::QuasiFold);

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

fn params(domain: &rs::Set, params: Option<Values>) -> PyResult<rs::Values> {
    let fixed = values(params);
    if fixed.len() != domain.parameters().len()
        || domain.parameters().iter().any(|p| !fixed.contains_key(p))
    {
        return Err(PyValueError::new_err("expected exactly the declared parameters"));
    }
    Ok(fixed)
}

macro_rules! guarded{
    ($name:ident, $($op:item),*)=>{
        #[pymethods]
        impl $name{
            #[getter]
            fn domain(&self)->Set{Set(self.0.domain().clone())}
            fn restrict(&self,py:Python<'_>,domain:&Set)->PyResult<Self>{
                detached(py,||self.0.restrict(&domain.0)).map(Self)
            }
            #[pyo3(signature=(coordinates, params=None, *, space=None))]
            fn evaluate(&self,py:Python<'_>,coordinates:Vec<Int>,params:Option<Values>,space:Option<&Bound<'_,PyAny>>)->PyResult<Option<Py<PyAny>>>{
                let fixed=crate::quasi::params(self.0.domain(),params)?;
                if self.0.domain().spaces().len()==0 {return Ok(None)}
                let pt=point(py,self.0.domain(),coordinates,space)?;
                detached(py,||self.0.evaluate(&pt,&fixed))?.as_ref().map(|q|fraction(py,q)).transpose()
            }
            #[pyo3(signature=(params=None,*,limit=10_000))]
            fn minimum(&self,py:Python<'_>,params:Option<Values>,limit:usize)->PyResult<Option<Py<PyAny>>>{
                let fixed=crate::quasi::params(self.0.domain(),params)?;
                detached(py,||self.0.minimum(&fixed,limit))?.as_ref().map(|q|fraction(py,q)).transpose()
            }
            #[pyo3(signature=(params=None,*,limit=10_000))]
            fn maximum(&self,py:Python<'_>,params:Option<Values>,limit:usize)->PyResult<Option<Py<PyAny>>>{
                let fixed=crate::quasi::params(self.0.domain(),params)?;
                detached(py,||self.0.maximum(&fixed,limit))?.as_ref().map(|q|fraction(py,q)).transpose()
            }
            $($op)*
        }
    }
}

guarded!(
    QuasiPolynomial,
    #[staticmethod]
    #[pyo3(signature=(domain,numerator,denominator=Int::from(1)))]
    fn constant(py: Python<'_>, domain: &Set, numerator: Int, denominator: Int) -> PyResult<Self> {
        if denominator == Int::from(0) {
            return Err(PyValueError::new_err("zero denominator"));
        }
        let c = rs::Rational::new(numerator.into(), denominator.into());
        detached(py, || rs::QuasiPolynomial::constant(&domain.0, c)).map(Self)
    },
    #[staticmethod]
    #[pyo3(signature=(domain, *, axes=None, params=None, constant=Int::from(0), divisor=Int::from(1)))]
    fn floor(
        py: Python<'_>,
        domain: &Set,
        axes: Option<BTreeMap<usize, Int>>,
        params: Option<Values>,
        constant: Int,
        divisor: Int,
    ) -> PyResult<Self> {
        let mut f = rs::LinearForm { constant: constant.into(), terms: Vec::new() };
        for (name, k) in values(params) {
            let i = domain
                .0
                .parameters()
                .iter()
                .position(|p| *p == name)
                .ok_or_else(|| PyValueError::new_err("unknown parameter"))?;
            f.terms.push((rs::Dim::Param(i), k));
        }
        f.terms.extend(axes.into_iter().flatten().map(|(i, k)| (rs::Dim::Input(i), k.into())));
        detached(py, || rs::QuasiPolynomial::floor(&domain.0, &f, divisor.into())).map(Self)
    },
    #[staticmethod]
    fn from_count(py: Python<'_>, count: &Polynomial) -> PyResult<Self> {
        detached(py, || rs::QuasiPolynomial::from_count(&count.0)).map(Self)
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
    fn union(&self, py: Python<'_>, other: &Self) -> PyResult<Self> {
        detached(py, || self.0.union(&other.0)).map(Self)
    },
    fn extend_zero(&self, py: Python<'_>, domain: &Set) -> PyResult<Self> {
        detached(py, || self.0.extend_zero(&domain.0)).map(Self)
    }
);

guarded!(
    QuasiFold,
    #[staticmethod]
    fn min(py: Python<'_>, items: Vec<Py<QuasiPolynomial>>) -> PyResult<Self> {
        detached(py, || {
            rs::QuasiFold::min(&items.iter().map(|v| v.get().0.clone()).collect::<Vec<_>>())
        })
        .map(Self)
    },
    #[staticmethod]
    fn max(py: Python<'_>, items: Vec<Py<QuasiPolynomial>>) -> PyResult<Self> {
        detached(py, || {
            rs::QuasiFold::max(&items.iter().map(|v| v.get().0.clone()).collect::<Vec<_>>())
        })
        .map(Self)
    },
    fn combine(&self, py: Python<'_>, other: &Self) -> PyResult<Self> {
        detached(py, || self.0.combine(&other.0)).map(Self)
    }
);
