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
use super::{COALESCE_PAIRS, Relation, Side, Space, aligned, lex_less, witness};
use crate::name::Var;
use crate::solver::{Atom, Formula, optional_proof};
use crate::{Affine, Error, LimitReason, Result, invalid};
use exact::Until;
pub(crate) use walk::{Walk, WalkSearch};

/// The distance that an edge covers on one axis.
fn distance(axis: usize) -> Affine {
    Affine::variable(Side::Output.var(axis)) - Affine::variable(Side::Input.var(axis))
}

// A single displacement is enough even with a nonconvex guard. For y=x+k*d
// exclude every k for which some edge numbered 0 <= j < k is missing.
fn translation(edges: &Formula, space: &Space) -> Result<Option<Formula>> {
    if let [row] = edges.clauses()
        && let Some(paths) = convex::straight(row, space.arity())
    {
        return Ok(Some(paths));
    }
    let Some(values) = edges.sample()? else { return Ok(Some(Formula::default())) };
    let (source, target, _) = witness(space, space, &values);
    let delta: Vec<_> =
        target.coordinates.iter().zip(&source.coordinates).map(|(b, a)| b - a).collect();
    let shift = |k: Affine| {
        let steps = delta.iter().enumerate();
        Formula::all(steps.map(|(i, d)| Atom::eq(distance(i) - k.clone() * d.clone())))
    };
    if edges.minus(&shift(Affine::constant(1)))?.sample()?.is_some() {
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
    let missing =
        Formula::all([Atom::ge(j.clone()), Atom::ge(k.clone() - j - Affine::constant(1))])
            .minus(&edge)?
            .project([step])?;
    let paths = shift(k.clone()).and(&Formula::all([Atom::ge(k - Affine::constant(1))]))?;
    Ok(Some(paths.minus(&missing)?.project([count])?))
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
    /// Check the induction base and step of a user-supplied reachability bound.
    pub fn bound(edges: &Relation, mut upper: Relation) -> Result<Self> {
        if !edges.is_subset(&upper)? || !upper.then(edges)?.is_subset(&upper)? {
            return Err(invalid("reachability bound does not contain every path"));
        }
        upper.1 = aligned(&edges.1, &upper.1);
        Ok(Self { exact: upper.is_subset(edges)?, relation: upper })
    }

    /// Compute positive-length paths within a frontier expansion budget.
    /// After exhaustion a strict lexicographic bound may prove acyclicity.
    /// An inconclusive search returns a limit error.
    pub fn compute(edges: &Relation, budget: usize) -> Result<Self> {
        if budget > 0 {
            let mut comparisons = COALESCE_PAIRS;
            if let Some(paths) = Self::saturate(edges, &mut comparisons, Until::Passes(budget))? {
                let simple = optional_proof(paths.simplify().map(Some))?;
                return Ok(Self { relation: simple.unwrap_or(paths), exact: true });
            }
            if edges.0.keys().all(|(a, b)| a == b) {
                let later = |n| lex_less(Side::Input, Side::Output, n);
                let bounds = edges.0.keys().map(|pair| (pair.clone(), later(pair.0.arity())));
                let upper = edges.with_pieces(bounds.collect());
                if edges.is_subset(&upper)? {
                    return Self::bound(edges, upper);
                }
            }
        }
        Err(Error::Limit(LimitReason::ReachabilityFrontier))
    }
}
