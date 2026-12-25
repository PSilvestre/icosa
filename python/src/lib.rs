//! Python bindings for the public Rust API. No solver or parsing logic lives here.
//! The `icosa` module at the end of this file lists every name that Python can import.
mod analysis;
mod builder;
mod diagnostics;
mod inspection;
mod notebook;
mod plot;
mod quasi;
mod scheduling;
use diagnostics::{error, evidence, failure};
use engine as rs;
use num_bigint::BigInt as Int;
use pyo3::{
    exceptions::{PyTypeError, PyValueError},
    prelude::*,
    types::PyDict,
};
use rs::schedule::explain::Explanation;
use std::collections::BTreeMap;
use std::sync::OnceLock;

/// Python integers cross the boundary as `BigInt` and parameter names as text.
type Values = BTreeMap<String, Int>;

fn values(params: Option<Values>) -> rs::Values {
    params.into_iter().flatten().map(|(k, v)| (rs::Name::text(&k), rs::Int::from(v))).collect()
}

// A mapping can include bindings shared across several objects. Named
// arguments target one object and catch spelling mistakes at the call site.
fn bindings(
    params: Option<Values>,
    named: Option<&Bound<'_, PyDict>>,
    declared: Option<&[rs::Name]>,
) -> PyResult<rs::Values> {
    let mut result = values(params);
    for (key, value) in named.into_iter().flatten() {
        let text = key.extract::<String>()?;
        let name = rs::Name::text(&text);
        if declared.is_some_and(|names| !names.contains(&name)) {
            return Err(PyTypeError::new_err(format!("unknown parameter {text:?}")));
        }
        if result.insert(name, value.extract::<Int>()?.into()).is_some() {
            return Err(PyTypeError::new_err(format!("parameter {text:?} was supplied twice")));
        }
    }
    Ok(result)
}

fn big(x: &rs::Int) -> Int {
    x.to_bigint()
}

fn bigs(xs: &[rs::Int]) -> Vec<Int> {
    xs.iter().map(big).collect()
}

fn parameters(params: &rs::Values) -> Values {
    params.iter().map(|(name, value)| (name.to_string(), big(value))).collect()
}

#[derive(IntoPyObject)]
enum Coordinate {
    Small(i64),
    Wide(Int),
}

type Point = (String, Vec<Coordinate>);

fn point(p: &rs::Point) -> Point {
    let coordinates = p.coordinates.iter().map(|x| match i64::try_from(x) {
        Ok(v) => Coordinate::Small(v),
        Err(_) => Coordinate::Wide(big(x)),
    });
    (p.space.name().to_string(), coordinates.collect())
}

macro_rules! space {
    ($class:ident, $($methods:item),* $(,)?) => {
        #[pyclass(frozen, mapping, module="icosa")]
        struct $class(rs::$class);
        #[pymethods]
        impl $class {
            #[new]
            fn new(py: Python<'_>, isl: &str) -> PyResult<Self> {
                detached(py, || isl.parse()).map(Self)
            }
            fn __str__(&self) -> String {
                self.0.to_string()
            }
            fn __repr__(&self) -> String {
                format!("{:#}", self.0)
            }
            #[getter]
            fn parameters(&self) -> Vec<String> {
                self.0.parameters().iter().map(ToString::to_string).collect()
            }
            /// Simplify constraints while preserving membership at every parameter binding.
            fn simplify(&self, py: Python<'_>) -> PyResult<Self> {
                detached(py, || self.0.simplify()).map(Self)
            }
            $($methods)*
        }
    }
}

macro_rules! algebra {
    ($class:ident, $prepared:ident, $($methods:item),* $(,)?) => {
        #[pyclass(frozen, module="icosa")]
        struct $prepared(rs::PreparedComparison<rs::$class>);

        #[pymethods]
        impl $prepared {
            fn __eq__(&self, py: Python<'_>, other: &Self) -> PyResult<bool> {
                detached(py, || self.0.is_equal(&other.0))
            }

            fn __le__(&self, py: Python<'_>, other: &Self) -> PyResult<bool> {
                detached(py, || self.0.is_subset(&other.0))
            }

            /// Return None if the local budget runs out before deciding equality.
            #[pyo3(signature=(other, *, budget))]
            fn try_is_equal(&self, py: Python<'_>, other: &Self, budget: usize) -> PyResult<Option<bool>> {
                detached(py, || rs::runtime::with_budget(budget, || self.0.is_equal(&other.0)))
            }

            /// Return None if the local budget runs out before deciding inclusion.
            #[pyo3(signature=(other, *, budget))]
            fn try_is_subset(&self, py: Python<'_>, other: &Self, budget: usize) -> PyResult<Option<bool>> {
                detached(py, || rs::runtime::with_budget(budget, || self.0.is_subset(&other.0)))
            }
        }

        space!($class,
            /// Substitute parameter values. Unbound names stay symbolic. Ignore extra bindings.
            #[pyo3(signature=(params=None, **named))]
            fn bind(&self, py: Python<'_>, params: Option<Values>, named: Option<&Bound<'_,PyDict>>) -> PyResult<Self> {
                let fixed = bindings(params, named, Some(self.0.parameters()))?;
                detached(py, || self.0.bind(&fixed)).map(Self)
            },
            /// True if some parameter assignment admits a member.
            fn __bool__(&self, py: Python<'_>) -> PyResult<bool> {
                self.is_empty(py).map(|empty| !empty)
            },
            /// Prepare repeated comparisons. Incomplete preparation preserves exact comparisons.
            #[pyo3(signature=(*, budget))]
            fn prepare_comparison(&self, py: Python<'_>, budget: usize) -> PyResult<$prepared> {
                detached(py, || self.0.clone().prepare_comparison(budget)).map($prepared)
            },
            #[staticmethod]
            fn union_all(py: Python<'_>, pieces: Vec<Py<Self>>) -> Self {
                py.detach(|| {
                    Self(rs::$class::union_all(pieces.iter().map(|piece| &piece.get().0)))
                })
            },
            fn __or__(&self, other: &Self) -> Self {
                Self(self.0.union(&other.0))
            },
            fn __and__(&self, py: Python<'_>, other: &Self) -> PyResult<Self> {
                detached(py, || self.0.intersection(&other.0)).map(Self)
            },
            fn __sub__(&self, py: Python<'_>, other: &Self) -> PyResult<Self> {
                detached(py, || self.0.difference(&other.0)).map(Self)
            },
            fn __eq__(&self, py: Python<'_>, other: &Self) -> PyResult<bool> {
                detached(py, || self.0.is_equal(&other.0))
            },
            fn __le__(&self, py: Python<'_>, other: &Self) -> PyResult<bool> {
                detached(py, || self.0.is_subset(&other.0))
            },
            /// Pair inputs whose respective outputs compare in strict lexicographic order.
            /// For sets, compare the points themselves.
            fn lex_less_than(&self, py: Python<'_>, other: &Self) -> PyResult<Relation> {
                detached(py, || self.0.lex_less_than(&other.0)).map(Relation)
            },
            fn is_empty(&self, py: Python<'_>) -> PyResult<bool> {
                detached(py, || self.0.is_empty())
            },
            fn affine_hull(&self, py:Python<'_>)->PyResult<Self>{
                detached(py,||self.0.affine_hull()).map(Self)
            },
            fn basic_pieces(&self,py:Python<'_>)->PyResult<inspection::Tuple>{
                inspection::pieces(py,&self.0)
            },
            /// Take the integer hull, which can fill holes. Use bind first to fix parameters.
            #[pyo3(signature=(*, budget=COUNT_WORK))]
            fn integer_hull(&self, py: Python<'_>, budget: usize) -> PyResult<Self> {
                detached(py, || within(budget, || self.0.integer_hull())).map(Self)
            },
            /// Simplify inside context. Membership may change outside it.
            fn gist(&self, py: Python<'_>, context: &Self) -> PyResult<Self> {
                detached(py, || self.0.gist(&context.0)).map(Self)
            },
            $($methods),*
        );
    }
}

space!(
    RationalSet,
    fn integer_points(&self) -> Set {
        Set(self.0.integer_points())
    },
    #[getter]
    fn pieces(&self) -> Vec<(String, Vec<Vec<Int>>)> {
        let rows = |p: &rs::Polyhedron| p.rows().iter().map(|r| bigs(r)).collect();
        self.0.pieces().map(|(space, p)| (space.name().to_string(), rows(p))).collect()
    }
);

/// Default work units of one count or convex hull.
const COUNT_WORK: usize = 1 << 20;

/// Run one operation within `budget` work units.
fn within<T>(budget: usize, operation: impl FnOnce() -> rs::Result<T>) -> rs::Result<T> {
    rs::runtime::with_budget(budget, operation)?
        .ok_or(rs::Error::Limit(rs::LimitReason::RequestWork))
}

type Histogram = Vec<(Vec<Int>, Int)>;
algebra!(
    Set,
    PreparedSet,
    fn vertices(&self, py: Python<'_>) -> PyResult<inspection::Tuple> {
        let vertices = detached(py, || rs::ParametricVertex::enumerate(&self.0))?;
        inspection::tuple(py, vertices.into_iter().map(|v| Ok(inspection::Vertex(v))))
    },
    fn stride(&self, py: Python<'_>, axis: usize) -> PyResult<inspection::Tuple> {
        inspection::strides(py, &self.0, axis)
    },
    fn fiber_stride(
        &self,
        py: Python<'_>,
        axis: usize,
        keep: Vec<usize>,
    ) -> PyResult<inspection::Tuple> {
        inspection::fibers(py, &self.0, axis, &keep)
    },
    /// Preview small finite inputs. Large or symbolic inputs show the constraints.
    fn _repr_html_(&self, py: Python<'_>) -> String {
        let diagram = |params: &rs::Values| icosa_plot::domain(&self.0, params, 64);
        py.detach(|| notebook::preview("Set", &self.0, diagram))
    },
    /// Plot the integer points at a fixed binding or a parameter sweep.
    #[pyo3(signature=(params=None, *, sweep=None, limit=128))]
    fn plot(
        &self,
        py: Python<'_>,
        params: Option<Values>,
        sweep: Option<plot::Sweep<'_>>,
        limit: usize,
    ) -> PyResult<plot::Figure> {
        plot::render(py, params, sweep, limit, |p| icosa_plot::domain(&self.0, p, limit))
    },
    /// One point and its parameter bindings, or None for the empty set.
    fn sample(&self, py: Python<'_>) -> PyResult<Option<(Point, Values)>> {
        detached(py, || self.0.sample()).map(|w| w.map(|(p, v)| (point(&p), parameters(&v))))
    },
    /// Test a concrete tuple in a fixed set without enumerating its points.
    fn __contains__(&self, py: Python<'_>, point: &builder::Tuples) -> PyResult<bool> {
        if !self.0.parameters().is_empty() {
            return Err(PyValueError::new_err(
                "bind the parameters with .bind(...) before testing membership",
            ));
        }
        let singleton = point.point_set()?;
        detached(py, || singleton.is_subset(&self.0))
    },
    fn project(&self, py: Python<'_>, axis: usize) -> PyResult<Self> {
        detached(py, || self.0.project(axis)).map(Self)
    },
    fn fix(&self, axis: usize, value: Int) -> PyResult<Self> {
        self.0.fix(axis, rs::Int::from(value)).map(Self).map_err(error)
    },
    /// Keep the parameter bindings in context while retaining the parameter names.
    fn assuming(&self, py: Python<'_>, context: &Self) -> PyResult<Self> {
        detached(py, || self.0.assuming(&context.0)).map(Self)
    },
    fn product(&self, other: &Self) -> PyResult<Relation> {
        self.0.product(&other.0).map(Relation).map_err(error)
    },
    /// Recover a relation from a set of [source -> target] pairs.
    fn unwrap(&self, py: Python<'_>) -> PyResult<Relation> {
        detached(py, || self.0.unwrap()).map(Relation)
    },
    fn identity(&self) -> PyResult<Relation> {
        self.0.identity().map(Relation).map_err(error)
    },
    fn bounds(&self, py: Python<'_>, axis: usize) -> PyResult<Bounds> {
        detached(py, || rs::AxisBounds::new(&self.0, axis)).map(Bounds)
    },
    #[pyo3(signature=(params=None, *, limit=10_000, **named))]
    fn points(
        &self,
        py: Python<'_>,
        params: Option<Values>,
        limit: usize,
        named: Option<&Bound<'_, PyDict>>,
    ) -> PyResult<Vec<Point>> {
        let fixed = bindings(params, named, Some(self.0.parameters()))?;
        detached(py, || self.0.points(&fixed, limit)).map(|v| v.iter().map(point).collect())
    },
    #[pyo3(signature=(params=None, *, budget=COUNT_WORK, **named))]
    fn count(
        &self,
        py: Python<'_>,
        params: Option<Values>,
        budget: usize,
        named: Option<&Bound<'_, PyDict>>,
    ) -> PyResult<Int> {
        let fixed = bindings(params, named, Some(self.0.parameters()))?;
        detached(py, || within(budget, || self.0.count(&fixed))).map(|n| big(&n))
    },
    /// Count each binding in order. The budget applies per count.
    #[pyo3(signature=(bindings, *, budget=COUNT_WORK))]
    fn count_many(
        &self,
        py: Python<'_>,
        bindings: Vec<Values>,
        budget: usize,
    ) -> PyResult<Vec<Int>> {
        evaluate_many(py, bindings, |params| within(budget, || self.0.count(params)))
    },
    #[pyo3(signature=(axis, params=None, *, budget=COUNT_WORK, **named))]
    fn sum(
        &self,
        py: Python<'_>,
        axis: usize,
        params: Option<Values>,
        budget: usize,
        named: Option<&Bound<'_, PyDict>>,
    ) -> PyResult<Int> {
        let fixed = bindings(params, named, Some(self.0.parameters()))?;
        detached(py, || within(budget, || self.0.sum(axis, &fixed))).map(|n| big(&n))
    },
    #[pyo3(signature=(suffix, params=None, *, limit=65_536, budget=COUNT_WORK, **named))]
    #[allow(clippy::too_many_arguments)]
    fn histogram(
        &self,
        py: Python<'_>,
        suffix: usize,
        params: Option<Values>,
        limit: usize,
        budget: usize,
        named: Option<&Bound<'_, PyDict>>,
    ) -> PyResult<Histogram> {
        let fixed = bindings(params, named, Some(self.0.parameters()))?;
        detached(py, || within(budget, || self.0.histogram(suffix, &fixed, limit)))
            .map(|m| m.iter().map(|(k, n)| (bigs(k), big(n))).collect())
    },
    #[pyo3(signature=(*, budget=COUNT_WORK))]
    fn cardinality(&self, py: Python<'_>, budget: usize) -> PyResult<Polynomial> {
        detached(py, || within(budget, || self.0.cardinality())).map(Polynomial)
    },
    #[pyo3(signature=(axes, *, budget=COUNT_WORK))]
    fn moment(&self, py: Python<'_>, axes: Vec<usize>, budget: usize) -> PyResult<Polynomial> {
        detached(py, || within(budget, || self.0.moment(&axes))).map(Polynomial)
    },
    /// Sum one scalar weight per distinct point over each parameter binding.
    #[pyo3(signature=(weights, *, budget=COUNT_WORK))]
    fn weighted(&self, py: Python<'_>, weights: &Relation, budget: usize) -> PyResult<Polynomial> {
        detached(py, || within(budget, || self.0.weighted(&weights.0))).map(Polynomial)
    }
);

#[pyclass(frozen, module = "icosa")]
struct Polynomial(rs::PiecewisePolynomial);

type Factor = (Values, Int, Int);
type Term = (Int, Int, Vec<Factor>);

fn factor((numerator, divisor): &(rs::Affine, rs::Int)) -> Factor {
    let coefficients = numerator.parameters().map(|(name, k)| (name.to_string(), big(k)));
    (coefficients.collect(), big(numerator.intercept()), big(divisor))
}

fn term((coefficient, factors): (&rs::Rational, &[(rs::Affine, rs::Int)])) -> Term {
    (big(coefficient.numer()), big(coefficient.denom()), factors.iter().map(factor).collect())
}

fn evaluate_many(
    py: Python<'_>,
    inputs: Vec<Values>,
    evaluate: impl Fn(&rs::Values) -> rs::Result<rs::Int> + Send,
) -> PyResult<Vec<Int>> {
    detached(py, move || {
        inputs.into_iter().map(|params| evaluate(&values(Some(params))).map(|n| big(&n))).collect()
    })
}

#[pymethods]
impl Polynomial {
    #[pyo3(signature=(params=None, **named))]
    fn __call__(&self, params: Option<Values>, named: Option<&Bound<'_, PyDict>>) -> PyResult<Int> {
        self.0.evaluate(&bindings(params, named, None)?).map(|n| big(&n)).map_err(error)
    }
    /// Evaluate a prepared symbolic result at many bindings in one call.
    fn evaluate_many(&self, py: Python<'_>, bindings: Vec<Values>) -> PyResult<Vec<Int>> {
        evaluate_many(py, bindings, |params| self.0.evaluate(params))
    }
    #[pyo3(signature=(*, budget=COUNT_WORK))]
    fn maximum(&self, py: Python<'_>, budget: usize) -> PyResult<Int> {
        detached(py, || within(budget, || self.0.maximum())).map(|n| big(&n))
    }
    /// Parameter bindings where the sum exceeds the threshold.
    #[pyo3(signature=(limit, *, budget=COUNT_WORK))]
    fn above(&self, py: Python<'_>, limit: Int, budget: usize) -> PyResult<Set> {
        detached(py, || within(budget, || self.0.above(&rs::Int::from(limit)))).map(Set)
    }
    /// Each piece is a guard and rational terms. Each factor is floor((dot(coefficients, parameters) + constant) / divisor).
    fn pieces(&self) -> Vec<(Set, Vec<Term>)> {
        self.0.pieces().map(|(s, p)| (Set(s.clone()), p.terms().map(term).collect())).collect()
    }
}

#[pyclass(frozen, module = "icosa")]
struct Bounds(rs::AxisBounds);

#[pymethods]
impl Bounds {
    #[pyo3(signature=(params=None, *, name=None, **named))]
    fn __call__(
        &self,
        params: Option<Values>,
        name: Option<&str>,
        named: Option<&Bound<'_, PyDict>>,
    ) -> PyResult<Option<(Option<Int>, Option<Int>)>> {
        let names: Vec<_> = self.0.domain().spaces().map(rs::Space::name).collect();
        let key = match name.map(rs::Name::text) {
            Some(label) if names.contains(&label) => label,
            Some(_) => return Err(PyValueError::new_err("unknown tuple name")),
            None if names.len() > 1 => {
                return Err(PyValueError::new_err("select a tuple with name="));
            }
            None => names.first().copied().unwrap_or(rs::Name::ANONYMOUS),
        };
        let bounds = self
            .0
            .evaluate(key, &bindings(params, named, Some(self.0.domain().parameters()))?)
            .map_err(error)?;
        Ok(bounds.map(|(low, high)| (low.as_ref().map(big), high.as_ref().map(big))))
    }
    #[getter]
    fn domain(&self) -> Set {
        Set(self.0.domain().clone())
    }
    #[getter]
    fn lower(&self) -> Relation {
        Relation(self.0.lower().graph().clone())
    }
    #[getter]
    fn upper(&self) -> Relation {
        Relation(self.0.upper().graph().clone())
    }
}

algebra!(
    Relation,
    PreparedRelation,
    /// Preview small finite inputs. Large or symbolic inputs show the constraints.
    fn _repr_html_(&self, py: Python<'_>) -> String {
        let diagram = |params: &rs::Values| icosa_plot::relation(&self.0, None, params, 24);
        py.detach(|| notebook::preview("Relation", &self.0, diagram))
    },
    /// Plot the pairs, optionally restricted to a domain.
    #[pyo3(signature=(params=None, *, domain=None, sweep=None, limit=128))]
    fn plot(
        &self,
        py: Python<'_>,
        params: Option<Values>,
        domain: Option<&Set>,
        sweep: Option<plot::Sweep<'_>>,
        limit: usize,
    ) -> PyResult<plot::Figure> {
        plot::render(py, params, sweep, limit, |p| {
            icosa_plot::relation(&self.0, domain.map(|d| &d.0), p, limit)
        })
    },
    /// One source, target and parameter assignment, or None for the empty relation.
    fn sample(&self, py: Python<'_>) -> PyResult<Option<(Point, Point, Values)>> {
        detached(py, || self.0.sample())
            .map(|w| w.map(|(a, b, v)| (point(&a), point(&b), parameters(&v))))
    },
    /// Count or filter distinct pairs as points in a set, retaining both tuple spaces.
    fn wrap(&self, py: Python<'_>) -> PyResult<Set> {
        detached(py, || self.0.wrap()).map(Set)
    },
    /// Split by (input name, arity), retaining all output spaces for each input.
    fn by_source(&self, py: Python<'_>) -> PyResult<BTreeMap<(String, usize), Self>> {
        let groups = detached(py, || self.0.by_source())?;
        let mut result = BTreeMap::new();
        for (source, relation) in groups {
            let key = (source.name().to_string(), source.arity());
            if result.insert(key, Self(relation)).is_some() {
                return Err(PyValueError::new_err("distinct input spaces share a name and arity"));
            }
        }
        Ok(result)
    },
    /// Name each input coordinate as a parameter of the output set.
    fn fibers(&self, py: Python<'_>, inputs: Vec<String>) -> PyResult<Set> {
        let names = inputs.iter().map(|name| rs::Name::text(name)).collect::<Vec<_>>();
        detached(py, || self.0.fibers(&names)).map(Set)
    },
    fn infinite_fibers(&self, py: Python<'_>) -> PyResult<Set> {
        detached(py, || self.0.infinite_fibers()).map(Set)
    },
    fn then(&self, py: Python<'_>, next: &Self) -> PyResult<Self> {
        detached(py, || self.0.then(&next.0)).map(Self)
    },
    /// Swap source and target, as in `reverse()`.
    #[getter]
    #[pyo3(name = "T")]
    fn transpose(&self) -> Self {
        self.reverse()
    },
    fn reverse(&self) -> Self {
        Self(self.0.reverse())
    },
    fn domain(&self, py: Python<'_>) -> PyResult<Set> {
        detached(py, || self.0.domain()).map(Set)
    },
    fn range(&self, py: Python<'_>) -> PyResult<Set> {
        detached(py, || self.0.range()).map(Set)
    },
    /// Outputs paired with at least one member of source.
    fn image(&self, py: Python<'_>, source: &Set) -> PyResult<Set> {
        detached(py, || self.0.image(&source.0)).map(Set)
    },
    fn __getitem__(&self, py: Python<'_>, source: &Set) -> PyResult<Set> {
        self.image(py, source)
    },
    /// Compute independent images in input order.
    fn image_many(&self, py: Python<'_>, sources: Vec<Py<Set>>) -> PyResult<Vec<Set>> {
        detached(py, || {
            sources.iter().map(|source| self.0.image(&source.get().0).map(Set)).collect()
        })
    },
    /// Inputs paired with at least one member of target.
    fn preimage(&self, py: Python<'_>, target: &Set) -> PyResult<Set> {
        detached(py, || self.0.preimage(&target.0)).map(Set)
    },
    /// Restrict either or both endpoints to the supplied sets.
    #[pyo3(signature=(source=None, target=None))]
    fn restrict(
        &self,
        py: Python<'_>,
        source: Option<&Set>,
        target: Option<&Set>,
    ) -> PyResult<Self> {
        detached(py, || match (source, target) {
            (Some(a), Some(b)) => self.0.restrict(&a.0, &b.0),
            (Some(a), None) => self.0.restrict_domain(&a.0),
            (None, Some(b)) => self.0.restrict_range(&b.0),
            (None, None) => Ok(self.0.clone()),
        })
        .map(Self)
    },
    fn lex_min(&self, py: Python<'_>) -> PyResult<Self> {
        detached(py, || self.0.lex_min()).map(|p| Self(p.into_graph()))
    },
    fn lex_max(&self, py: Python<'_>) -> PyResult<Self> {
        detached(py, || self.0.lex_max()).map(|p| Self(p.into_graph()))
    },
    fn is_single_valued(&self, py: Python<'_>) -> PyResult<bool> {
        detached(py, || self.0.is_single_valued())
    },
    fn is_injective(&self, py: Python<'_>) -> PyResult<bool> {
        detached(py, || self.0.is_injective())
    },
    fn power(&self, py: Python<'_>, steps: usize) -> PyResult<Self> {
        detached(py, || self.0.power(steps)).map(Self)
    },
    #[pyo3(signature=(*,budget=64))]
    fn closure(&self, py: Python<'_>, budget: usize) -> PyResult<Closure> {
        let paths = detached(py, || rs::Closure::compute(&self.0, budget))?;
        Closure::wrap(py, paths)
    },
    #[pyo3(signature=(*,budget=64))]
    fn powers(&self, py: Python<'_>, budget: usize) -> PyResult<Closure> {
        Closure::wrap(py, detached(py, || self.0.powers(budget))?)
    },
    #[pyo3(signature=(params=None, *, limit=10_000, **named))]
    fn pairs(
        &self,
        py: Python<'_>,
        params: Option<Values>,
        limit: usize,
        named: Option<&Bound<'_, PyDict>>,
    ) -> PyResult<Vec<(Point, Point)>> {
        let fixed = bindings(params, named, Some(self.0.parameters()))?;
        detached(py, || self.0.pairs(&fixed, limit))
            .map(|v| v.iter().map(|(a, b)| (point(a), point(b))).collect())
    }
);

#[pyclass(frozen, get_all, module = "icosa")]
struct Closure {
    exact: bool,
    relation: Py<Relation>,
}

impl Closure {
    fn wrap(py: Python<'_>, paths: rs::Closure) -> PyResult<Self> {
        let (relation, exact) = paths.into_parts();
        Ok(Self { exact, relation: Py::new(py, Relation(relation))? })
    }
}

/// Limits, cancellation, counters and an optional worker pool for one operation.
#[pyclass(frozen, module = "icosa")]
struct Request {
    inner: rs::Request,
    context: Option<Py<Context>>,
    report: Option<Box<OnceLock<Explanation>>>,
}

impl Request {
    fn over(inner: rs::Request, explain: bool, context: Option<Py<Context>>) -> Self {
        Self { inner, context, report: explain.then(Box::default) }
    }
}

#[pymethods]
impl Request {
    #[new]
    #[pyo3(signature=(*, limit=None, timeout_ms=None, workspace_limit=None, explain=false, context=None))]
    fn new(
        limit: Option<usize>,
        timeout_ms: Option<u64>,
        workspace_limit: Option<usize>,
        explain: bool,
        context: Option<Py<Context>>,
    ) -> PyResult<Self> {
        use std::time::{Duration, Instant};
        let deadline = timeout_ms
            .map(|ms| {
                Instant::now()
                    .checked_add(Duration::from_millis(ms))
                    .ok_or_else(|| PyValueError::new_err("timeout too large"))
            })
            .transpose()?;
        let inner = rs::Request::new(limit, deadline).with_workspace_limit(workspace_limit);
        Ok(Self::over(inner, explain, context))
    }
    /// Evidence of the last search in the operation, including failed attempts.
    #[getter]
    fn explanation<'py>(&self, py: Python<'py>) -> PyResult<Option<Bound<'py, PyAny>>> {
        let report = self.report.as_ref().and_then(|slot| slot.get());
        report.map(|report| evidence(py, report)).transpose()
    }
    /// Call `operation()` once and return its result.
    ///
    /// Every algebra and scheduling call inside shares this request, including
    /// operators. With a context the operation runs on a thread of its pool,
    /// otherwise on this thread. `rank` and `Case.solve` start their own
    /// requests, so call them outside.
    /// An exception raised by the operation propagates unchanged. A normal
    /// return after cancellation, the deadline or an exhausted limit raises
    /// the request's error. Threads started by the operation and deferred
    /// work such as generators run outside the request.
    fn run(&self, py: Python<'_>, operation: Py<PyAny>) -> PyResult<Option<Py<PyAny>>> {
        let mut returned = None;
        let mut enter = || {
            let mut call = || {
                self.inner.run(|| {
                    returned = Some(Python::attach(|py| operation.call0(py)));
                    Ok(())
                })
            };
            let Some(slot) = &self.report else { return call() };
            let (finished, mut report) = Explanation::run(call);
            // An exception passes through the engine as a value.
            if let Some(Err(exception)) = &returned
                && let Some((name, detail)) = failure(exception)
            {
                report.outcome = name;
                report.detail = Some(detail);
            }
            if report.solver.is_some() {
                let _ = slot.set(report);
            }
            finished
        };
        let finished = py.detach(|| match &self.context {
            Some(context) => context.get().0.run(enter),
            None => enter(),
        });
        let value = returned.transpose()?;
        finished.map_err(error)?;
        Ok(value)
    }
    fn cancel(&self) {
        self.inner.cancel();
    }
    #[getter]
    fn workspace_limit(&self) -> Option<usize> {
        self.inner.workspace_limit()
    }
    #[getter]
    fn peak_workspace_bytes(&self) -> usize {
        self.inner.peak_workspace_bytes()
    }
    #[getter]
    fn stats(&self) -> BTreeMap<&'static str, usize> {
        let mut stats = BTreeMap::from([("total", self.inner.total())]);
        stats.extend(self.inner.counts());
        stats
    }
}

/// A reusable worker pool. Pass it to a `Request`.
#[pyclass(frozen, module = "icosa")]
struct Context(rs::Context);

#[pymethods]
impl Context {
    #[new]
    fn new(py: Python<'_>, workers: usize) -> PyResult<Self> {
        detached(py, || rs::Context::new(workers)).map(Self)
    }

    #[getter]
    fn workers(&self) -> usize {
        self.0.workers()
    }
}

/// Release the interpreter lock during `operation` and raise its failure in Python.
/// The operation charges the request that is active on this thread.
fn detached<T: Send>(
    py: Python<'_>,
    operation: impl FnOnce() -> rs::Result<T> + Send,
) -> PyResult<T> {
    py.detach(operation).map_err(error)
}

#[pymodule]
mod icosa {
    #[pymodule_export]
    use super::{
        Bounds, Closure, Context, Polynomial, PreparedRelation, PreparedSet, RationalSet, Relation,
        Request, Set,
        analysis::{
            Demand, DemandResult, Scope,
            storage::{Donation, OrderWitness, Reuse, StorageAnalysis, StorageCheck, Times},
        },
        builder::{Builder, Expr, Predicate, Space, Tuples, indices, param, params, spaces, var},
        diagnostics::{
            BudgetExceeded, Cancelled, Conflict, Cycle, CycleAnalysis, Deadline, DependenceWitness,
            Exhausted, MemoryBudgetExceeded, Stalled, Unbounded, Violation,
        },
        inspection::Vertex,
        plot::{Figure, curve, plot, tradeoffs},
        quasi::{QuasiFold, QuasiPolynomial},
        scheduling::loops::LoopNodeView,
        scheduling::{
            Problem, Rule,
            access::{Accesses, Dependences},
            rank,
            result::rewrite::{Rewrite, ScheduleGroup},
            result::{CheckedPlan, Edit, MemoryPlan, Observation, Schedule},
            solver::{Case, Goals, Solver},
        },
    };
}
