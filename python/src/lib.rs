//! Python bindings for the public Rust API. No solver or parsing logic lives here.
//! The `icosa` module at the end of this file lists every name that Python can import.
mod analysis;
mod builder;
mod diagnostics;
mod errors;
mod figure;
mod inspection;
mod notebook;
mod piecewise;
mod plot;
mod quasi;
mod request;
mod scheduling;
use engine as rs;
use errors::error;
use num_bigint::BigInt as Int;
use pyo3::{
    exceptions::{PyTypeError, PyValueError},
    prelude::*,
    types::{PyDict, PyType},
};
use request::{detached, searching};
use std::collections::{BTreeMap, BTreeSet};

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

/// The distinct names in several parameter lists.
fn declared<'a>(lists: impl IntoIterator<Item = &'a [rs::Name]>) -> Vec<rs::Name> {
    let names: BTreeSet<_> = lists.into_iter().flatten().copied().collect();
    names.into_iter().collect()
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

/// The point of a flat tuple space.
fn event((name, coordinates): (String, Vec<Int>)) -> PyResult<rs::Point> {
    let space = rs::Space::tuple(name.as_str(), coordinates.len()).map_err(|e| error(e.into()))?;
    Ok(rs::Point { space, coordinates: coordinates.into_iter().map(Into::into).collect() })
}

macro_rules! space {
    ($(#[$doc:meta])* $class:ident = $inner:path, $($methods:item),* $(,)?) => {
        $(#[$doc])*
        #[pyclass(frozen, mapping, module="icosa")]
        struct $class($inner);
        #[pymethods]
        impl $class {
            #[new]
            fn new(py: Python<'_>, isl: &str) -> PyResult<Self> {
                detached(py, || isl.parse()).map(Self)
            }
            fn __str__(&self, py: Python<'_>) -> String {
                py.detach(|| self.0.to_string())
            }
            fn __repr__(&self, py: Python<'_>) -> String {
                py.detach(|| format!("{:#}", self.0))
            }
            fn __reduce__<'py>(slf: &Bound<'py, Self>) -> (Bound<'py, PyType>, (String,)) {
                (slf.get_type(), (slf.get().__str__(slf.py()),))
            }
            /// The parameter names in name order, including unused ones.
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
    ($(#[$doc:meta])* $class:ident, $prepared:ident, $($methods:item),* $(,)?) => {
        /// An input with precomputed ranges for repeated comparisons.
        #[pyclass(frozen, module="icosa")]
        struct $prepared(rs::algebra::PreparedComparison<rs::$class>);

        #[pymethods]
        impl $prepared {
            fn __repr__(&self) -> &'static str {
                concat!(stringify!($prepared), "()")
            }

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

        space!($(#[$doc])* $class = rs::$class,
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
            /// Unite many inputs at once.
            #[staticmethod]
            fn union_all(py: Python<'_>, pieces: Vec<Py<Self>>) -> Self {
                py.detach(|| {
                    Self(rs::$class::union_all(pieces.iter().map(|piece| &piece.get().0)))
                })
            },
            fn __or__(&self, py: Python<'_>, other: &Self) -> Self {
                Self(py.detach(|| self.0.union(&other.0)))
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
            /// True if no parameter assignment admits a member.
            fn is_empty(&self, py: Python<'_>) -> PyResult<bool> {
                detached(py, || self.0.is_empty())
            },
            /// The smallest affine superset, per space.
            fn affine_hull(&self, py: Python<'_>) -> PyResult<Self> {
                detached(py, || self.0.affine_hull()).map(Self)
            },
            /// The constraints as (signature, parameters, conjunctions) for each space.
            fn basic_pieces(&self, py: Python<'_>) -> PyResult<inspection::Tuple> {
                inspection::pieces(py, &self.0)
            },
            /// Take the integer hull, which can fill holes. Use bind first to fix parameters.
            #[pyo3(signature=(*, budget=None))]
            fn integer_hull(&self, py: Python<'_>, budget: Option<usize>) -> PyResult<Self> {
                searching(py, || within(budget, || self.0.integer_hull())).map(Self)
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
    /// A union of closed rational polyhedra.
    RationalSet = rs::optimization::RationalSet,
    /// The integer points of every piece.
    fn integer_points(&self) -> Set {
        Set(self.0.integer_points())
    },
    /// The tuple name and halfspaces of each piece. A row holds the parameter coefficients, the
    /// tuple coefficients and the constant of a nonnegative expression.
    #[getter]
    fn pieces(&self) -> Vec<(String, Vec<Vec<Int>>)> {
        let rows = |p: &rs::optimization::Polyhedron| p.rows().iter().map(|r| bigs(r)).collect();
        self.0.pieces().map(|(space, p)| (space.name().to_string(), rows(p))).collect()
    }
);

/// Run one operation within `budget` work units, or without a limit of its own.
fn within<T>(budget: Option<usize>, operation: impl FnOnce() -> rs::Result<T>) -> rs::Result<T> {
    let Some(budget) = budget else { return operation() };
    rs::runtime::with_budget(budget, operation)?.ok_or(rs::Error::Limit(rs::runtime::Limit::Work))
}

type Histogram = Vec<(Vec<Int>, Int)>;

/// Integer bounds, where None marks an unbounded side.
type Range = (Option<Int>, Option<Int>);

fn range((low, high): (Option<rs::Int>, Option<rs::Int>)) -> Range {
    (low.as_ref().map(big), high.as_ref().map(big))
}

fn name(text: &str) -> rs::Name {
    rs::Name::text(text)
}

#[derive(FromPyObject)]
enum Member {
    Tuple(Py<builder::Tuples>),
    Point((String, Vec<Int>)),
}

algebra!(
    /// Integer points of named tuple spaces, with free integer parameters.
    Set,
    PreparedSet,
    /// The (name, arity) of every declared space, including empty ones.
    #[getter]
    fn spaces(&self) -> Vec<(String, usize)> {
        self.0.spaces().map(|space| (space.name().to_string(), space.arity())).collect()
    },
    /// The least point of each space at a fixed binding.
    #[pyo3(signature=(params=None, **named))]
    fn lex_min(
        &self,
        py: Python<'_>,
        params: Option<Values>,
        named: Option<&Bound<'_, PyDict>>,
    ) -> PyResult<Vec<Point>> {
        let fixed = bindings(params, named, Some(self.0.parameters()))?;
        searching(py, || self.0.lex_min(&fixed)).map(|points| points.iter().map(point).collect())
    },
    /// Rename every tuple called `old`.
    fn rename(&self, py: Python<'_>, old: &str, new: &str) -> PyResult<Self> {
        detached(py, || self.0.rename(name(old), name(new))).map(Self)
    },
    /// Keep the listed old coordinates in order. None adds an unconstrained one.
    fn select(&self, py: Python<'_>, axes: Vec<Option<usize>>) -> PyResult<Self> {
        detached(py, || self.0.select(&axes)).map(Self)
    },
    /// Make coordinate `i` the old coordinate `order[i]`.
    fn permute(&self, py: Python<'_>, order: Vec<usize>) -> PyResult<Self> {
        detached(py, || self.0.permute(&order)).map(Self)
    },
    /// Inclusive bounds of one coordinate over all points and parameters. None if empty.
    fn axis_range(&self, py: Python<'_>, axis: usize) -> PyResult<Option<Range>> {
        detached(py, || self.0.axis_range(axis)).map(|bounds| bounds.map(range))
    },
    /// True if every binding admits at most one point.
    fn is_singleton(&self, py: Python<'_>) -> PyResult<bool> {
        detached(py, || self.0.is_singleton())
    },
    /// Rational vertices of a single conjunction per space.
    fn vertices(&self, py: Python<'_>) -> PyResult<inspection::Tuple> {
        let vertices = detached(py, || rs::algebra::ParametricVertex::enumerate(&self.0))?;
        inspection::tuple(py, vertices.into_iter().map(|v| Ok(inspection::ParametricVertex(v))))
    },
    /// The spacing of one coordinate, as (signature, result) for each space.
    fn stride(&self, py: Python<'_>, axis: usize) -> PyResult<inspection::Tuple> {
        inspection::strides(py, &self.0, axis)
    },
    /// The spacing of one coordinate relative to the parameters and the `keep` coordinates.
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
    /// Plot the integer points at a fixed binding or a parameter sweep. `arrows` names
    /// relations to draw between points of one space.
    #[pyo3(signature=(params=None, *, arrows=None, sweep=None, limit=128, **named))]
    fn plot(
        &self,
        py: Python<'_>,
        params: Option<Values>,
        arrows: Option<&Bound<'_, PyDict>>,
        sweep: Option<figure::Sweep<'_>>,
        limit: usize,
        named: Option<&Bound<'_, PyDict>>,
    ) -> PyResult<figure::Figure> {
        let arrows = arrows.map(|named| {
            let pair = |(name, relation): (Bound<'_, PyAny>, Bound<'_, PyAny>)| {
                let relation = relation.extract::<PyRef<'_, Relation>>()?.0.clone();
                Ok((name.extract::<String>()?, relation))
            };
            named.iter().map(pair).collect::<PyResult<Vec<_>>>()
        });
        let arrows = arrows.transpose()?;
        let maps = arrows.iter().flatten().map(|(_, relation)| relation.parameters());
        let known = declared(maps.chain([self.0.parameters()]));
        let params = bindings(params, named, Some(&known))?;
        figure::render(py, params, sweep, limit, |p| match &arrows {
            None => icosa_plot::domain(&self.0, p, limit),
            Some(arrows) => {
                let named: Vec<_> = arrows.iter().map(|(n, r)| (n.as_str(), r)).collect();
                icosa_plot::arrows(&self.0, &named, p, limit)
            }
        })
    },
    /// One point and its parameter bindings, or None for the empty set.
    fn sample(&self, py: Python<'_>) -> PyResult<Option<(Point, Values)>> {
        detached(py, || self.0.sample()).map(|w| w.map(|(p, v)| (point(&p), parameters(&v))))
    },
    fn __contains__(&self, py: Python<'_>, member: Member) -> PyResult<bool> {
        if !self.0.parameters().is_empty() {
            return Err(PyValueError::new_err(
                "bind the parameters with .bind(...) before testing membership",
            ));
        }
        let point = match member {
            Member::Tuple(tuple) => tuple.get().concrete()?,
            Member::Point(point) => event(point)?,
        };
        let (name, arity) = (point.space.name(), point.space.arity());
        let alike = |space: &rs::Space| space.name() == name && space.arity() == arity;
        if self.0.spaces().any(|space| space.parts().is_some() && alike(space)) {
            return Err(PyValueError::new_err("unwrap() the pairs before testing membership"));
        }
        detached(py, || {
            rs::algebra::set([rs::algebra::tuple(name, point.coordinates)], [])?.is_subset(&self.0)
        })
    },
    /// Drop one coordinate.
    fn project(&self, py: Python<'_>, axis: usize) -> PyResult<Self> {
        detached(py, || self.0.project(axis)).map(Self)
    },
    /// Keep the points with this value of one coordinate.
    fn fix(&self, py: Python<'_>, axis: usize, value: Int) -> PyResult<Self> {
        detached(py, || self.0.fix(axis, rs::Int::from(value))).map(Self)
    },
    /// Keep the parameter bindings in context while retaining the parameter names.
    fn assuming(&self, py: Python<'_>, context: &Self) -> PyResult<Self> {
        detached(py, || self.0.assuming(&context.0)).map(Self)
    },
    /// All pairs from this set to `other` at equal parameters.
    fn product(&self, py: Python<'_>, other: &Self) -> PyResult<Relation> {
        detached(py, || self.0.product(&other.0)).map(Relation)
    },
    /// Recover a relation from a set of [source -> target] pairs.
    fn unwrap(&self, py: Python<'_>) -> PyResult<Relation> {
        detached(py, || self.0.unwrap()).map(Relation)
    },
    /// Pair each point with itself.
    fn identity(&self, py: Python<'_>) -> PyResult<Relation> {
        detached(py, || self.0.identity()).map(Relation)
    },
    /// Symbolic bounds of one coordinate as functions of the parameters.
    fn bounds(&self, py: Python<'_>, axis: usize) -> PyResult<AxisBounds> {
        detached(py, || rs::algebra::AxisBounds::new(&self.0, axis)).map(AxisBounds)
    },
    /// Enumerate the points at a fixed binding, up to `limit`.
    #[pyo3(signature=(params=None, *, limit=10_000, **named))]
    fn points(
        &self,
        py: Python<'_>,
        params: Option<Values>,
        limit: usize,
        named: Option<&Bound<'_, PyDict>>,
    ) -> PyResult<Vec<Point>> {
        let fixed = bindings(params, named, Some(self.0.parameters()))?;
        searching(py, || self.0.points(&fixed, limit)).map(|v| v.iter().map(point).collect())
    },
    /// Count the points at a fixed binding.
    #[pyo3(signature=(params=None, *, budget=None, **named))]
    fn count(
        &self,
        py: Python<'_>,
        params: Option<Values>,
        budget: Option<usize>,
        named: Option<&Bound<'_, PyDict>>,
    ) -> PyResult<Int> {
        let fixed = bindings(params, named, Some(self.0.parameters()))?;
        searching(py, || within(budget, || self.0.count(&fixed))).map(|n| big(&n))
    },
    /// Count each binding in order. The budget applies per count.
    #[pyo3(signature=(bindings, *, budget=None))]
    fn count_many(
        &self,
        py: Python<'_>,
        bindings: Vec<Values>,
        budget: Option<usize>,
    ) -> PyResult<Vec<Int>> {
        evaluate_many(py, bindings, |params| within(budget, || self.0.count(params)))
    },
    /// Sum one coordinate over the points at a fixed binding.
    #[pyo3(signature=(axis, params=None, *, budget=None, **named))]
    fn sum(
        &self,
        py: Python<'_>,
        axis: usize,
        params: Option<Values>,
        budget: Option<usize>,
        named: Option<&Bound<'_, PyDict>>,
    ) -> PyResult<Int> {
        let fixed = bindings(params, named, Some(self.0.parameters()))?;
        searching(py, || within(budget, || self.0.sum(axis, &fixed))).map(|n| big(&n))
    },
    /// Count the points for each value of the last `suffix` coordinates.
    #[pyo3(signature=(suffix, params=None, *, limit=65_536, budget=None, **named))]
    #[allow(clippy::too_many_arguments)]
    fn histogram(
        &self,
        py: Python<'_>,
        suffix: usize,
        params: Option<Values>,
        limit: usize,
        budget: Option<usize>,
        named: Option<&Bound<'_, PyDict>>,
    ) -> PyResult<Histogram> {
        let fixed = bindings(params, named, Some(self.0.parameters()))?;
        searching(py, || within(budget, || self.0.histogram(suffix, &fixed, limit)))
            .map(|m| m.iter().map(|(k, n)| (bigs(k), big(n))).collect())
    },
    /// The number of points as a function of the parameters.
    #[pyo3(signature=(*, budget=None))]
    fn cardinality(&self, py: Python<'_>, budget: Option<usize>) -> PyResult<PiecewisePolynomial> {
        let sum = searching(py, || within(budget, || self.0.cardinality()))?;
        Ok(PiecewisePolynomial { inner: sum, parameters: self.0.parameters().to_vec() })
    },
    /// The sum of the product of these coordinates as a function of the parameters.
    #[pyo3(signature=(axes, *, budget=None))]
    fn moment(
        &self,
        py: Python<'_>,
        axes: Vec<usize>,
        budget: Option<usize>,
    ) -> PyResult<PiecewisePolynomial> {
        let sum = searching(py, || within(budget, || self.0.moment(&axes)))?;
        Ok(PiecewisePolynomial { inner: sum, parameters: self.0.parameters().to_vec() })
    },
    /// Sum one scalar weight per distinct point over each parameter binding.
    #[pyo3(signature=(weights, *, budget=None))]
    fn weighted(
        &self,
        py: Python<'_>,
        weights: &Relation,
        budget: Option<usize>,
    ) -> PyResult<PiecewisePolynomial> {
        let sum = searching(py, || within(budget, || self.0.weighted(&weights.0)))?;
        let parameters = declared([self.0.parameters(), weights.0.parameters()]);
        Ok(PiecewisePolynomial { inner: sum, parameters })
    }
);

/// An exact sum over a set, as a function of the parameters.
#[pyclass(frozen, module = "icosa")]
struct PiecewisePolynomial {
    inner: rs::algebra::PiecewisePolynomial,
    parameters: Vec<rs::Name>,
}

type Factor = (Values, Int, Int);
type Term = (Int, Int, Vec<Factor>);

fn factor((numerator, divisor): &(rs::Affine, rs::Int)) -> Factor {
    let coefficients = numerator.parameters().map(|(name, k)| (name.to_string(), big(k)));
    (coefficients.collect(), big(numerator.intercept()), big(divisor))
}

fn term((coefficient, factors): (&rs::optimization::Rational, &[(rs::Affine, rs::Int)])) -> Term {
    (big(coefficient.numer()), big(coefficient.denom()), factors.iter().map(factor).collect())
}

fn evaluate_many(
    py: Python<'_>,
    inputs: Vec<Values>,
    evaluate: impl Fn(&rs::Values) -> rs::Result<rs::Int> + Send + Sync,
) -> PyResult<Vec<Int>> {
    let inputs: Vec<_> = inputs.into_iter().map(|params| values(Some(params))).collect();
    searching(py, || inputs.iter().map(|params| evaluate(params).map(|n| big(&n))).collect())
}

#[pymethods]
impl PiecewisePolynomial {
    /// The value at one binding of every parameter.
    #[pyo3(signature=(params=None, **named))]
    fn __call__(
        &self,
        py: Python<'_>,
        params: Option<Values>,
        named: Option<&Bound<'_, PyDict>>,
    ) -> PyResult<Int> {
        let fixed = bindings(params, named, Some(&self.parameters))?;
        detached(py, || self.inner.evaluate(&fixed)).map(|n| big(&n))
    }

    fn __repr__(&self) -> String {
        let (names, pieces) = (self.parameters().join(", "), self.inner.pieces().count());
        format!("PiecewisePolynomial([{names}], pieces={pieces})")
    }

    /// The parameter names in name order.
    #[getter]
    fn parameters(&self) -> Vec<String> {
        self.parameters.iter().map(ToString::to_string).collect()
    }

    /// Evaluate many bindings in one call.
    fn evaluate_many(&self, py: Python<'_>, bindings: Vec<Values>) -> PyResult<Vec<Int>> {
        evaluate_many(py, bindings, |params| self.inner.evaluate(params))
    }

    /// The greatest value over all bindings.
    #[pyo3(signature=(*, budget=None))]
    fn maximum(&self, py: Python<'_>, budget: Option<usize>) -> PyResult<Int> {
        searching(py, || within(budget, || self.inner.maximum())).map(|n| big(&n))
    }

    /// The bindings where the sum exceeds the threshold.
    #[pyo3(signature=(limit, *, budget=None))]
    fn above(&self, py: Python<'_>, limit: Int, budget: Option<usize>) -> PyResult<Set> {
        let limit = rs::Int::from(limit);
        searching(py, || within(budget, || self.inner.above(&limit))).map(Set)
    }

    /// Each piece is a guard and rational terms. Each factor is
    /// floor((dot(coefficients, parameters) + constant) / divisor).
    fn pieces(&self) -> Vec<(Set, Vec<Term>)> {
        let pieces = self.inner.pieces();
        pieces.map(|(s, p)| (Set(s.clone()), p.terms().map(term).collect())).collect()
    }
}

/// Symbolic lower and upper bounds of one coordinate. Call it at a binding.
#[pyclass(frozen, module = "icosa")]
struct AxisBounds(rs::algebra::AxisBounds);

#[pymethods]
impl AxisBounds {
    /// The inclusive (lower, upper) bounds at one binding, or None without points.
    #[pyo3(signature=(params=None, *, name=None, **named))]
    fn __call__(
        &self,
        py: Python<'_>,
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
        let fixed = bindings(params, named, Some(self.0.domain().parameters()))?;
        detached(py, || self.0.evaluate(key, &fixed)).map(|bounds| bounds.map(range))
    }

    fn __repr__(&self) -> String {
        format!("AxisBounds({:#})", self.0.domain())
    }

    /// The bindings with points.
    #[getter]
    fn domain(&self) -> Set {
        Set(self.0.domain().clone())
    }

    /// The map to the least value, where one exists.
    #[getter]
    fn lower(&self) -> Relation {
        Relation(self.0.lower().graph().clone())
    }

    /// The map to the greatest value, where one exists.
    #[getter]
    fn upper(&self) -> Relation {
        Relation(self.0.upper().graph().clone())
    }
}

algebra!(
    /// Pairs of integer points in named tuple spaces, with free integer parameters.
    Relation,
    PreparedRelation,
    /// Target minus source for pairs within one space.
    fn deltas(&self, py: Python<'_>) -> PyResult<Set> {
        detached(py, || self.0.deltas()).map(Set)
    },
    /// Like `lex_min`, but drop sources without a least target.
    fn first(&self, py: Python<'_>) -> PyResult<Self> {
        detached(py, || self.0.first()).map(Self)
    },
    /// Like `lex_max`, but drop sources without a greatest target.
    fn last(&self, py: Python<'_>) -> PyResult<Self> {
        detached(py, || self.0.last()).map(Self)
    },
    /// Rename every source tuple and every target tuple.
    fn relabel(&self, py: Python<'_>, source: &str, target: &str) -> PyResult<Self> {
        detached(py, || self.0.relabel(name(source), name(target))).map(Self)
    },
    /// Keep the listed source and target coordinates in order.
    fn keep_axes(&self, py: Python<'_>, source: Vec<usize>, target: Vec<usize>) -> PyResult<Self> {
        detached(py, || self.0.keep_axes(&source, &target)).map(Self)
    },
    /// Pair the sources that share a target.
    fn domain_product(&self, py: Python<'_>, other: &Self) -> PyResult<Self> {
        detached(py, || self.0.domain_product(&other.0)).map(Self)
    },
    /// Pair the targets that share a source.
    fn range_product(&self, py: Python<'_>, other: &Self) -> PyResult<Self> {
        detached(py, || self.0.range_product(&other.0)).map(Self)
    },
    /// Preview small finite inputs. Large or symbolic inputs show the constraints.
    fn _repr_html_(&self, py: Python<'_>) -> String {
        let diagram = |params: &rs::Values| icosa_plot::relation(&self.0, None, params, 24);
        py.detach(|| notebook::preview("Relation", &self.0, diagram))
    },
    /// Plot the pairs, optionally restricted to a domain.
    #[pyo3(signature=(params=None, *, domain=None, sweep=None, limit=128, **named))]
    #[allow(clippy::too_many_arguments)]
    fn plot(
        &self,
        py: Python<'_>,
        params: Option<Values>,
        domain: Option<&Set>,
        sweep: Option<figure::Sweep<'_>>,
        limit: usize,
        named: Option<&Bound<'_, PyDict>>,
    ) -> PyResult<figure::Figure> {
        let sets = domain.map(|domain| domain.0.parameters());
        let known = declared(sets.into_iter().chain([self.0.parameters()]));
        let params = bindings(params, named, Some(&known))?;
        figure::render(py, params, sweep, limit, |p| {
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
    /// Inputs with infinitely many outputs.
    fn infinite_fibers(&self, py: Python<'_>) -> PyResult<Set> {
        detached(py, || self.0.infinite_fibers()).map(Set)
    },
    /// Compose in traversal order: this relation, then `next`.
    fn then(&self, py: Python<'_>, next: &Self) -> PyResult<Self> {
        searching(py, || self.0.then(&next.0)).map(Self)
    },
    /// The same as `reverse()`.
    #[getter]
    #[pyo3(name = "T")]
    fn transpose(&self) -> Self {
        self.reverse()
    },
    /// Swap source and target.
    fn reverse(&self) -> Self {
        Self(self.0.reverse())
    },
    /// All sources.
    fn domain(&self, py: Python<'_>) -> PyResult<Set> {
        detached(py, || self.0.domain()).map(Set)
    },
    /// All targets.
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
        searching(py, || {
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
    /// Keep the least target of each source. Raises Unbounded without one.
    fn lex_min(&self, py: Python<'_>) -> PyResult<Self> {
        searching(py, || self.0.lex_min()).map(|p| Self(p.into_graph()))
    },
    /// Keep the greatest target of each source. Raises Unbounded without one.
    fn lex_max(&self, py: Python<'_>) -> PyResult<Self> {
        searching(py, || self.0.lex_max()).map(|p| Self(p.into_graph()))
    },
    /// True if each source has at most one target.
    fn is_single_valued(&self, py: Python<'_>) -> PyResult<bool> {
        detached(py, || self.0.is_single_valued())
    },
    /// True if each target has at most one source.
    fn is_injective(&self, py: Python<'_>) -> PyResult<bool> {
        detached(py, || self.0.is_injective())
    },
    /// Compose the relation with itself `steps` times.
    fn power(&self, py: Python<'_>, steps: usize) -> PyResult<Self> {
        searching(py, || self.0.power(steps)).map(Self)
    },
    /// Reach over one or more steps. Without a proof within `budget`, a superset.
    #[pyo3(signature=(*,budget=4096))]
    fn closure(&self, py: Python<'_>, budget: usize) -> PyResult<Closure> {
        let paths = searching(py, || rs::algebra::Closure::compute(&self.0, budget))?;
        Closure::wrap(py, paths)
    },
    /// Pair each step count `[k]` with the wrapped pairs that `k` steps connect.
    #[pyo3(signature=(*,budget=4096))]
    fn powers(&self, py: Python<'_>, budget: usize) -> PyResult<Closure> {
        Closure::wrap(py, searching(py, || self.0.powers(budget))?)
    },
    /// Enumerate the pairs at a fixed binding, up to `limit`.
    #[pyo3(signature=(params=None, *, limit=10_000, **named))]
    fn pairs(
        &self,
        py: Python<'_>,
        params: Option<Values>,
        limit: usize,
        named: Option<&Bound<'_, PyDict>>,
    ) -> PyResult<Vec<(Point, Point)>> {
        let fixed = bindings(params, named, Some(self.0.parameters()))?;
        searching(py, || self.0.pairs(&fixed, limit))
            .map(|v| v.iter().map(|(a, b)| (point(a), point(b))).collect())
    }
);

/// Pairs that a relation connects over many steps.
#[pyclass(frozen, get_all, module = "icosa")]
struct Closure {
    /// Whether every pair of `relation` is a real path. Otherwise it is a superset.
    is_exact: bool,
    /// The connected pairs.
    relation: Py<Relation>,
}

#[pymethods]
impl Closure {
    fn __repr__(&self) -> String {
        let exact = if self.is_exact { "True" } else { "False" };
        format!("Closure(is_exact={exact}, {:#})", self.relation.get().0)
    }
}

impl Closure {
    fn wrap(py: Python<'_>, paths: rs::algebra::Closure) -> PyResult<Self> {
        let (relation, is_exact) = paths.into_parts();
        Ok(Self { is_exact, relation: Py::new(py, Relation(relation))? })
    }
}

/// Exact integer sets and relations, and checked schedules over them.
#[pymodule]
mod icosa {
    use pyo3::{exceptions::PyBaseException, prelude::*, types::PyType};

    #[pymodule_export]
    use super::{
        AxisBounds, Closure, PiecewisePolynomial, PreparedRelation, PreparedSet, RationalSet,
        Relation, Set,
        analysis::{
            Demand, DemandResult, Scope,
            storage::{Donation, Reuse, StorageAnalysis, StorageCheck, Times},
        },
        builder::{Builder, Expr, Predicate, Space, Tuples, indices, param, params, spaces, var},
        diagnostics::{Conflict, DependenceWitness, OrderWitness},
        errors::{
            Cancelled, Cycle, Deadline, Error, Exhausted, Limit, MemoryBudget, Stalled, Unbounded,
            Violation,
        },
        figure::{Figure, curve, tradeoffs},
        inspection::ParametricVertex,
        piecewise::{Piecewise, PreparedPiecewise},
        plot::plot,
        quasi::{QuasiFold, QuasiPolynomial},
        request::{Context, Request},
        scheduling::loops::{Kernel, LoopNode, outline, rust},
        scheduling::shape::{Form, Loops, Shape},
        scheduling::{
            Problem, Rule,
            access::{Accesses, Dependences},
            bound::BoundSchedule,
            cycle::CycleAnalysis,
            rank,
            result::rewrite::{Rewrite, ScheduleGroup},
            result::{Band, CheckedPlan, Edit, MemoryPlan, Observation, Schedule},
            solver::{Case, Goals, Solver},
        },
    };

    /// Values never change, so a copy of one is the value itself.
    #[pymodule_init]
    fn init(module: &Bound<'_, PyModule>) -> PyResult<()> {
        let py = module.py();
        module.add("__version__", env!("CARGO_PKG_VERSION"))?;
        let same = py.eval(c"lambda value, memo=None: value", None, None)?;
        let request = py.get_type::<Request>();
        for item in module.dict().values() {
            let Ok(class) = item.cast::<PyType>() else { continue };
            if class.is_subclass_of::<PyBaseException>()? || class.is(&request) {
                continue;
            }
            class.setattr("__copy__", &same)?;
            class.setattr("__deepcopy__", &same)?;
        }
        Ok(())
    }
}
