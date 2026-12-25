//! The extension lowers Python operators to the Rust builder directly.
use super::{Relation, Set, error, request::detached};
use engine as rs;
use pyo3::{
    basic::CompareOp,
    exceptions::{PyTypeError, PyValueError},
    prelude::*,
    types::PyType,
};

/// A symbolic integer expression over coordinates and parameters.
#[pyclass(frozen, from_py_object, module = "icosa")]
#[derive(Clone)]
pub(super) struct Expr(rs::Expr);

/// A symbolic condition. Combine conditions with `&`, `|` and `~`.
#[pyclass(frozen, from_py_object, module = "icosa")]
#[derive(Clone)]
pub(super) struct Predicate(rs::algebra::Predicate);

#[derive(FromPyObject)]
pub(super) enum Operand {
    Symbol(Expr),
    Number(num_bigint::BigInt),
}
impl Operand {
    pub(super) fn expr(self) -> rs::Expr {
        match self {
            Self::Symbol(x) => x.0,
            Self::Number(n) => rs::Int::from(n).into(),
        }
    }
}

#[pymethods]
impl Expr {
    #[new]
    fn new(name: &str) -> Self {
        Self(rs::Expr::var(name))
    }
    fn __repr__(&self) -> String {
        self.0.to_string()
    }
    /// Require start <= self < stop. One argument means start is zero.
    #[pyo3(signature=(start, stop=None, /))]
    fn in_range(&self, start: Operand, stop: Option<Operand>) -> Predicate {
        let (lo, hi) = match stop {
            Some(stop) => (start.expr(), stop.expr()),
            None => (rs::Expr::constant(0), start.expr()),
        };
        Predicate(self.0.ge(lo) & self.0.lt(hi))
    }
    /// The smaller of two expressions.
    fn min(&self, other: Operand) -> Self {
        Self(self.0.min(other.expr()))
    }
    /// The larger of two expressions.
    fn max(&self, other: Operand) -> Self {
        Self(self.0.max(other.expr()))
    }
    fn __add__(&self, x: Operand) -> Self {
        Self(&self.0 + x.expr())
    }
    fn __radd__(&self, x: Operand) -> Self {
        self.__add__(x)
    }
    fn __sub__(&self, x: Operand) -> Self {
        Self(&self.0 - x.expr())
    }
    fn __rsub__(&self, x: Operand) -> Self {
        Self(x.expr() - &self.0)
    }
    fn __neg__(&self) -> Self {
        Self(-self.0.clone())
    }
    fn __mul__(&self, k: num_bigint::BigInt) -> Self {
        Self(&self.0 * rs::Int::from(k))
    }
    fn __rmul__(&self, k: num_bigint::BigInt) -> Self {
        self.__mul__(k)
    }
    fn __floordiv__(&self, d: num_bigint::BigInt) -> Self {
        Self(self.0.clone().floor_div(rs::Int::from(d)))
    }
    fn __mod__(&self, d: num_bigint::BigInt) -> Self {
        Self(&self.0 % rs::Int::from(d))
    }
    fn __richcmp__(&self, other: Operand, op: CompareOp) -> Predicate {
        let x = other.expr();
        Predicate(match op {
            CompareOp::Lt => self.0.lt(x),
            CompareOp::Le => self.0.le(x),
            CompareOp::Eq => self.0.equal(x),
            CompareOp::Ne => self.0.different(x),
            CompareOp::Gt => self.0.gt(x),
            CompareOp::Ge => self.0.ge(x),
        })
    }
    fn __bool__(&self) -> PyResult<bool> {
        Err(PyTypeError::new_err(
            "a symbolic coordinate has no truth value. Compare it with a bound, e.g. i < N",
        ))
    }
}

#[pymethods]
impl Predicate {
    fn __repr__(&self) -> String {
        self.0.to_string()
    }
    fn __and__(&self, rhs: &Self) -> Self {
        Self(self.0.clone() & rhs.0.clone())
    }
    fn __or__(&self, rhs: &Self) -> Self {
        Self(self.0.clone() | rhs.0.clone())
    }
    fn __invert__(&self) -> Self {
        Self(!self.0.clone())
    }
    fn __bool__(&self) -> PyResult<bool> {
        Err(PyTypeError::new_err(
            "Symbolic predicates have no truth value. Avoid chained comparisons and 'and'/'or'. \
             Use A[i].where(0 <= i, i < N), A[i].where(i.in_range(N)), or combine predicates with & and |.",
        ))
    }
}

/// A free integer parameter.
#[pyfunction]
pub(super) fn param(name: &str) -> Expr {
    Expr(rs::Expr::param(name))
}

/// A coordinate bound by a tuple within a single piece.
#[pyfunction]
pub(super) fn var(name: &str) -> Expr {
    Expr::new(name)
}

fn declarations<T>(names: &[String], create: impl Fn(&str) -> T) -> Vec<T> {
    match names {
        [words] if !words.is_empty() => words.split_whitespace().map(create).collect(),
        _ => names.iter().map(|name| create(name)).collect(),
    }
}

/// Declare free parameters from a whitespace-separated string or separate names.
#[pyfunction]
#[pyo3(signature=(*names))]
pub(super) fn params(names: Vec<String>) -> Vec<Expr> {
    declarations(&names, param)
}

/// Declare local coordinates from a whitespace-separated string or separate names.
#[pyfunction]
#[pyo3(signature=(*names))]
pub(super) fn indices(names: Vec<String>) -> Vec<Expr> {
    declarations(&names, var)
}

/// Declare tuple spaces from a whitespace-separated string or separate names.
#[pyfunction]
#[pyo3(signature=(*names))]
pub(super) fn spaces(names: Vec<String>) -> Vec<Space> {
    declarations(&names, Space::new)
}

#[derive(FromPyObject)]
enum Axes {
    One(Operand),
    Many(Vec<Operand>),
}

/// Index with coordinates to build a tuple, or use space[()] for a scalar.
#[pyclass(frozen, mapping, eq, hash, module = "icosa")]
#[derive(PartialEq, Eq, Hash)]
pub(super) struct Space(rs::Name);

#[pymethods]
impl Space {
    #[new]
    fn new(name: &str) -> Self {
        Self(rs::Name::text(name))
    }

    fn __repr__(&self) -> String {
        self.0.to_string()
    }

    fn __reduce__<'py>(slf: &Bound<'py, Self>) -> (Bound<'py, PyType>, (String,)) {
        (slf.get_type(), (slf.get().__repr__(),))
    }

    fn __getitem__(&self, axes: Axes) -> Tuples {
        let axes = match axes {
            Axes::One(x) => vec![x],
            Axes::Many(xs) => xs,
        };
        Tuples(vec![rs::algebra::tuple(self.0, axes.into_iter().map(Operand::expr))])
    }
}

/// Tuple expressions pending shared predicates.
#[pyclass(frozen, name = "_Tuples", module = "icosa")]
pub(super) struct Tuples(Vec<rs::algebra::Tuple>);

impl Tuples {
    /// The one point without symbols.
    pub(super) fn concrete(&self) -> PyResult<rs::Point> {
        let [point] = self.0.as_slice() else {
            return Err(PyTypeError::new_err("membership requires one concrete point"));
        };
        point.evaluate(&rs::Values::new()).map_err(|e| match e {
            rs::Error::Missing(name) => PyTypeError::new_err(format!(
                "membership requires a concrete point. Replace {name} with an integer"
            )),
            other => error(other),
        })
    }

    fn endpoint(&self) -> PyResult<rs::algebra::Tuple> {
        let [point] = self.0.as_slice() else {
            return Err(PyValueError::new_err(
                "use one tuple per endpoint and union the relations",
            ));
        };
        Ok(point.clone())
    }
}

#[pymethods]
impl Tuples {
    fn __repr__(&self) -> String {
        self.0.iter().map(ToString::to_string).collect::<Vec<_>>().join(" | ")
    }

    fn __or__(&self, other: &Self) -> Self {
        Self(self.0.iter().chain(&other.0).cloned().collect())
    }

    /// Build a set, applying the predicates independently to every tuple.
    #[pyo3(name = "where", signature=(*guards))]
    fn filter(&self, py: Python<'_>, guards: Vec<Predicate>) -> PyResult<Set> {
        detached(py, || rs::algebra::set(self.0.iter().cloned(), guards.into_iter().map(|g| g.0)))
            .map(Set)
    }

    /// Build a relation with shared coordinate names and optional predicates.
    #[pyo3(signature=(target, *guards))]
    fn to(&self, py: Python<'_>, target: &Self, guards: Vec<Predicate>) -> PyResult<Relation> {
        let source = self.endpoint()?;
        let target = target.endpoint()?;
        detached(py, || source.to(target, guards.into_iter().map(|g| g.0))).map(Relation)
    }
}

type Endpoint = (String, Vec<Operand>);
fn tuple((name, axes): Endpoint) -> rs::algebra::Tuple {
    rs::algebra::tuple(name.as_str(), axes.into_iter().map(Operand::expr))
}

/// Builds sets and relations from (name, coordinates) tuples with declared parameters.
#[pyclass(frozen, module = "icosa")]
pub(super) struct Builder(rs::Builder);

#[pymethods]
impl Builder {
    #[new]
    #[pyo3(signature=(parameters=None))]
    fn new(parameters: Option<Vec<String>>) -> PyResult<Self> {
        let parameters = parameters.unwrap_or_default();
        rs::Builder::new(parameters.iter().map(String::as_str)).map(Self).map_err(error)
    }

    fn __repr__(&self) -> &'static str {
        "Builder()"
    }

    /// Add local variables that only the guards use.
    fn exists(&self, py: Python<'_>, names: Vec<String>) -> PyResult<Self> {
        detached(py, || self.0.exists(names.iter().map(String::as_str))).map(Self)
    }

    /// Build a set of one tuple.
    #[pyo3(signature=(point, guards=None))]
    fn set(
        &self,
        py: Python<'_>,
        point: Endpoint,
        guards: Option<Vec<Predicate>>,
    ) -> PyResult<Set> {
        let guards = guards.into_iter().flatten().map(|g| g.0);
        detached(py, || self.0.set(tuple(point), guards)).map(Set)
    }

    /// Build a relation between two tuples.
    #[pyo3(signature=(source, target, guards=None))]
    fn relation(
        &self,
        py: Python<'_>,
        source: Endpoint,
        target: Endpoint,
        guards: Option<Vec<Predicate>>,
    ) -> PyResult<Relation> {
        let guards = guards.into_iter().flatten().map(|g| g.0);
        detached(py, || self.0.relation(tuple(source), tuple(target), guards)).map(Relation)
    }
}
