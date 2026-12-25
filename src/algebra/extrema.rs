mod lattice;
pub use lattice::{FiberStride, Stride};
mod vertices;
use super::space::{OUTPUT, Pair, axis_values, replaced};
use super::{Pieces, Piecewise, Point, Relation, Set, Side, Space, Union, bind};
use crate::name::Var;
use crate::solver::{Atom, Formula};
use crate::{Affine, Error, Int, Name, Result, Values, invalid};
pub use vertices::ParametricVertex;

/// The domain contains one zero-dimensional tuple per nonempty fiber.
/// A missing endpoint on that domain means the axis is unbounded on that side.
/// The two scalar endpoints and the domain are computed together.
///
/// ```compile_fail
/// # use icosa::algebra::{AxisBounds, Piecewise};
/// fn replace_endpoint(bounds: &mut AxisBounds, arbitrary: Piecewise) {
///     bounds.lower = arbitrary;
/// }
/// ```
#[derive(Clone, Debug)]
pub struct AxisBounds {
    domain: Set,
    lower: Piecewise,
    upper: Piecewise,
}

// With no parameters only the two extrema and emptiness are observable.
// Optimize on the original integer columns, so no floor witness needs a
// projection. Filling interior holes preserves both endpoints and each
// unbounded direction.
pub(super) fn fixed_axis(f: &Formula, x: Var) -> Result<Formula> {
    let Some(bounds) = f.image_bounds(&Affine::variable(x))? else {
        return Ok(Formula::default());
    };
    let output = Affine::variable(OUTPUT);
    let lo = bounds.min.map(|n| Atom::ge(output.clone() - Affine::constant(n)));
    let hi = bounds.max.map(|n| Atom::ge(Affine::constant(n) - output));
    Ok(Formula::all(lo.into_iter().chain(hi)))
}

impl AxisBounds {
    /// Fibers with at least one point, including fibers with infinite bounds.
    pub fn domain(&self) -> &Set {
        &self.domain
    }

    /// Minimum on fibers bounded below.
    pub fn lower(&self) -> &Piecewise {
        &self.lower
    }

    /// Maximum on fibers bounded above.
    pub fn upper(&self) -> &Piecewise {
        &self.upper
    }

    /// Move out the domain, minimum and maximum without copying their formulas.
    pub fn into_parts(self) -> (Set, Piecewise, Piecewise) {
        (self.domain, self.lower, self.upper)
    }

    /// Move out the graphs of the minimum and the maximum. An end is [`Error::Unbounded`] when
    /// the axis has no bound on that side at some nonempty fiber.
    pub fn into_graphs(self) -> Result<[Result<Relation>; 2]> {
        let Self { domain, lower, upper } = self;
        let end = |bound: Piecewise| -> Result<Result<Relation>> {
            let graph = bound.into_graph();
            let everywhere = graph.domain()?.is_equal(&domain)?;
            Ok(if everywhere { Ok(graph) } else { Err(Error::Unbounded) })
        };
        Ok([end(lower)?, end(upper)?])
    }

    /// Inclusive minimum and maximum of one axis, independently of other axes.
    pub fn new(set: &Set, axis: usize) -> Result<Self> {
        let mut graph = Union(Pieces::new(), set.parameters().to_vec());
        for (space, f) in &set.0 {
            let n = space.arity();
            if space.parts().is_some() || axis >= n {
                return Err(invalid("bound axis outside tuple"));
            }
            let key = (space.with_arity(0)?, space.with_arity(1)?);
            let output = if set.parameters().is_empty() && f.variables().any(Var::is_local) {
                fixed_axis(f, Side::Input.var(axis))?
            } else {
                axis_values(f, Side::Input, n, axis)?
            };
            if graph.0.insert(key, output).is_some() {
                return Err(invalid("ambiguous tuple name in axis bounds"));
            }
        }
        Ok(AxisBounds {
            domain: graph.domain()?,
            lower: Piecewise(graph.first()?),
            upper: Piecewise(graph.last()?),
        })
    }

    /// A missing fiber returns None. An unbounded endpoint is None within a present pair.
    pub fn evaluate(
        &self,
        name: Name,
        params: &Values,
    ) -> Result<Option<(Option<Int>, Option<Int>)>> {
        let Some(domain) = self.domain.0.get(&Space::tuple(name, 0)?) else { return Ok(None) };
        if bind(domain, params)?.sample()?.is_none() {
            return Ok(None);
        }
        let point = Point::new(name, Vec::<Int>::new());
        let get = |bound: &Piecewise| -> Result<Option<Int>> {
            Ok(bound.evaluate(&point, params)?.and_then(|mut p| p.coordinates.pop()))
        };
        Ok(Some((get(&self.lower)?, get(&self.upper)?)))
    }
}

impl Set {
    /// The least and the greatest value of one axis over all points and all parameter values,
    /// `None` at an end without a bound. `None` for an empty set.
    ///
    /// ```
    /// use icosa::Set;
    /// let points: Set = "[N] -> { A[i] : 3 <= i < N }".parse()?;
    /// assert_eq!(points.axis_range(0)?, Some((Some(3.into()), None)));
    /// # Ok::<(), icosa::Error>(())
    /// ```
    pub fn axis_range(&self, axis: usize) -> Result<Option<(Option<Int>, Option<Int>)>> {
        let mut range: Option<(Option<Int>, Option<Int>)> = None;
        for (space, f) in &self.0 {
            if axis >= space.arity() {
                return Err(invalid("axis outside tuple"));
            }
            let Some(bounds) = f.image_bounds(&Affine::variable(Side::Input.var(axis)))? else {
                continue;
            };
            range = Some(match range {
                None => (bounds.min, bounds.max),
                Some((low, high)) => (
                    low.zip(bounds.min).map(|(a, b)| a.min(b)),
                    high.zip(bounds.max).map(|(a, b)| a.max(b)),
                ),
            });
        }
        Ok(range)
    }
}

/// The least and the greatest value of each output axis of a relation, as functions of the input
/// coordinates and the parameters. They are defined at every input of the relation.
#[derive(Clone, Debug)]
pub struct Hull {
    lower: Vec<Piecewise>,
    upper: Vec<Piecewise>,
    exact: bool,
}

impl Hull {
    /// The least value of each output axis, a function with one output coordinate.
    pub fn lower(&self) -> &[Piecewise] {
        &self.lower
    }

    /// The greatest value of each output axis.
    pub fn upper(&self) -> &[Piecewise] {
        &self.upper
    }

    /// Whether each pair in the box that the bounds span is a pair of the relation.
    pub fn exact(&self) -> bool {
        self.exact
    }
}

impl Relation {
    /// The bounds of each output axis. Every output space must have the same arity, and distinct
    /// output spaces need disjoint inputs. Returns [`Error::Unbounded`](crate::Error::Unbounded)
    /// if an axis has no bound at some input.
    pub fn hull(&self) -> Result<Hull> {
        let mut arities = self.0.keys().map(|(_, b)| b.arity());
        let n = arities.next().unwrap_or(0);
        if arities.any(|m| m != n) {
            return Err(invalid("hull of output spaces with different arities"));
        }
        if !self.disjoint_spaces(Side::Output)? {
            return Err(invalid("hull of output spaces that share an input"));
        }
        let (mut lower, mut upper) = (Vec::with_capacity(n), Vec::with_capacity(n));
        // The box starts as every output at each input of the relation; each axis then
        // narrows it to its bounds. Starting from the relation itself would make it exact.
        let mut hull =
            self.map_pieces(|key, f| Ok((key.clone(), f.clone().project(Side::Output.vars(n))?)))?;
        let (low, high) = (Var::Temporary(0), Var::Temporary(1));
        for j in 0..n {
            let value = Affine::variable(Side::Output.var(j));
            let column = self
                .map_pieces(|key, f| Ok((one_axis(key)?, axis_values(f, Side::Output, n, j)?)))?;
            let (least, greatest) = (column.lex_min()?, column.lex_max()?);
            for (key, f) in &mut hull.0 {
                let narrow = one_axis(key)?;
                let bound = |graph: &Piecewise, x| {
                    let values = graph.graph().0.get(&narrow);
                    values.map_or_else(Formula::default, |f| replaced(f, OUTPUT, x))
                };
                let between = Formula::all([
                    Atom::ge(value.clone() - Affine::variable(low)),
                    Atom::ge(Affine::variable(high) - value.clone()),
                ]);
                let spanned = bound(&least, low)
                    .and(&bound(&greatest, high))?
                    .and(&between)?
                    .project([low, high])?;
                *f = f.and(&spanned)?;
            }
            lower.push(least);
            upper.push(greatest);
        }
        let exact = hull.is_subset(self)?;
        Ok(Hull { lower, upper, exact })
    }
}

/// The pair of spaces with a one-dimensional output of the same name.
fn one_axis((a, b): &Pair) -> Result<Pair> {
    Ok((a.clone(), b.with_arity(1)?))
}
