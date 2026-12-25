//! Positive-length reachability. A frontier contains real paths only.
//! Acceleration repeats a proved translation while every edge exists.
mod convex;
mod cycle;
mod demand;
pub use demand::{Demand, DemandResult, DemandStatus};
mod eliminate;
mod exact;
mod finite;
mod powers;
mod scope;
pub use scope::Scope;
mod walk;
use super::{Relation, Side, Space, witness};
use crate::name::Var;
use crate::solver::{Atom, Formula, optional_proof};
use crate::{Affine, Int, Result, invalid};
pub(crate) use walk::{Walk, WalkSearch};

/// The distance that an edge covers on one axis.
fn distance(axis: usize) -> Affine {
    Affine::variable(Side::Output.var(axis)) - Affine::variable(Side::Input.var(axis))
}

// A single displacement is enough even with a nonconvex guard.
// One unit for each comparison. Too few leave the question undecided.
fn translation(edges: &Formula, space: &Space, units: &mut usize) -> Result<Option<Formula>> {
    if let [row] = edges.clauses()
        && let Some(paths) = convex::straight(row, space.arity())
    {
        return Ok(Some(paths));
    }
    let Some(values) = edges.sample()? else { return Ok(Some(Formula::default())) };
    let (source, target, _) = witness(space, space, &values);
    let delta: Vec<_> =
        target.coordinates.iter().zip(&source.coordinates).map(|(b, a)| b - a).collect();
    let once = shift(&delta, &Affine::constant(1));
    let Some(others) = edges.without_bounded(&once, units)? else { return Ok(None) };
    if others.feasible()? {
        return Ok(None);
    }
    // A guarded jump that cannot follow itself already contains all its
    // repetitions. Keep its original guard and avoid a redundant lattice.
    let next = edges.replace(|x| match x {
        Var::Input(axis) => Affine::variable(Var::Output(axis)),
        Var::Output(axis) => {
            Affine::variable(x) + Affine::constant(delta[usize::from(axis)].clone())
        }
        _ => Affine::variable(x),
    });
    if edges.and(&next)?.sample()?.is_none() {
        return Ok(Some(edges.clone()));
    }
    repeated(edges, &delta, units)
}

/// The pairs `k` displacements apart.
fn shift(delta: &[Int], k: &Affine) -> Formula {
    let steps = delta.iter().enumerate();
    Formula::all(steps.map(|(i, d)| Atom::eq(distance(i) - k.clone() * d.clone())))
}

// For y=x+k*d exclude every k for which some edge numbered 0 <= j < k is missing.
fn repeated(edges: &Formula, delta: &[Int], units: &mut usize) -> Result<Option<Formula>> {
    let (count, step) = (Var::Temporary(0), Var::Temporary(1));
    let k = Affine::variable(count);
    let j = Affine::variable(step);
    let edge = edges.replace(|x| {
        let (axis, n) = match x {
            Var::Input(axis) => (axis, j.clone()),
            Var::Output(axis) => (axis, j.clone() + Affine::constant(1)),
            _ => return Affine::variable(x),
        };
        Affine::variable(Var::Input(axis)) + n * delta[usize::from(axis)].clone()
    });
    let steps = Formula::all([Atom::ge(j.clone()), Atom::ge(k.clone() - j - Affine::constant(1))]);
    let Some(missing) = steps.without_bounded(&edge, units)? else { return Ok(None) };
    let missing = missing.project([step])?;
    let paths = shift(delta, &k).and(&Formula::all([Atom::ge(k - Affine::constant(1))]))?;
    let Some(paths) = paths.without_bounded(&missing, units)? else { return Ok(None) };
    paths.project([count]).map(Some)
}

/// A proved upper bound. Membership establishes a path only when exact.
#[derive(Debug, Clone)]
pub struct Closure {
    relation: Relation,
    exact: bool,
}

impl Closure {
    pub fn relation(&self) -> &Relation {
        &self.relation
    }
    pub fn is_exact(&self) -> bool {
        self.exact
    }
    /// Move out the positive path bound together with its proof status.
    pub fn into_parts(self) -> (Relation, bool) {
        (self.relation, self.exact)
    }
}

impl Relation {
    /// Compose exactly `steps` edges. Zero is outside the positive powers.
    pub fn power(&self, steps: usize) -> Result<Self> {
        if steps == 0 {
            return Err(invalid("expected a positive exponent"));
        }
        if steps == 1 {
            return Ok(self.clone());
        }
        let half = self.power(steps / 2)?;
        let square = half.then(&half)?;
        if steps.is_multiple_of(2) { Ok(square) } else { square.then(self) }
    }
}

impl Closure {
    /// Positive-length paths, exact when [`Self::try_exact`] completes within `budget` and the
    /// fixed caps of the solver. Otherwise a cover: every pair of a start and an end of an edge.
    /// If each edge increases lexicographically, the cover holds only increasing pairs and proves
    /// that no path returns.
    pub fn compute(edges: &Relation, budget: usize) -> Result<Self> {
        if let Some(paths) = optional_proof(Self::try_exact(edges, budget))? {
            let simple = optional_proof(paths.simplify().map(Some))?;
            return Ok(Self { relation: simple.unwrap_or(paths), exact: true });
        }
        let (starts, ends) = (edges.domain()?, edges.range()?);
        let relation = match optional_proof(cycle::increasing(edges))? {
            Some(order) => order.restrict(&starts, &ends)?,
            None => starts.product(&ends)?,
        };
        let exact = optional_proof(relation.is_subset(edges).map(Some))? == Some(true);
        Ok(Self { relation, exact })
    }
}
