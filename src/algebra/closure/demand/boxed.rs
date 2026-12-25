use super::DemandResult;
use crate::algebra::space::{OUTPUT, axis_values, replaced};
use crate::algebra::{COALESCE_PAIRS, Pieces, Side, extrema::fixed_axis};
use crate::name::Var;
use crate::runtime::Traversal;
use crate::solver::{Atom, Formula};
use crate::{Affine, Result, Set, Space};

impl DemandResult {
    /// Keep declared points between the demanded extremes of each unprotected axis.
    /// Bounds apply separately per space and parameter value. An empty fiber stays
    /// empty even when every axis is protected. A protected axis keeps its declared
    /// constraints, including any coupling to narrowed axes.
    pub fn boxed(&self, protected: impl Fn(&Space, usize) -> bool) -> Result<Set> {
        let mut pieces = Pieces::new();
        let mut visits = Traversal::default();
        let mut comparisons = COALESCE_PAIRS;
        for (space, points) in &self.points.0 {
            let n = space.arity();
            visits.add(n + 1)?;
            let declared = self.scope.declared(space);
            if points == declared {
                pieces.insert(space.clone(), declared.clone());
                continue;
            }
            let mut kept = declared.clone();
            let mut axes = (0..n).filter(|&i| !protected(space, i)).peekable();
            if axes.peek().is_none() {
                let active = points.clone().project(Side::Input.vars(n))?;
                kept = kept.clip(&[&active], &mut comparisons)?;
            }
            for i in axes {
                let x = Side::Input.var(i);
                if self.points.parameters().is_empty() {
                    let span = replaced(&fixed_axis(points, x)?, OUTPUT, x);
                    kept = kept.clip(&[&span], &mut comparisons)?;
                } else {
                    let [low, high] = span(&axis_values(points, Side::Input, n, i)?, x)?;
                    kept = kept.clip(&[&low, &high], &mut comparisons)?;
                }
            }
            pieces.insert(space.clone(), kept);
        }
        Ok(self.points.with_pieces(pieces))
    }
}

// An axis value lies in the span iff some demanded value is at most it and
// another is at least it. Independent witnesses also cover unbounded fibers.
fn span(values: &Formula, x: Var) -> Result<[Formula; 2]> {
    let side = |a, b| {
        let test = Atom::ge(Affine::variable(a) - Affine::variable(b));
        values.and(&Formula::all([test]))?.project([OUTPUT])
    };
    Ok([side(x, OUTPUT)?, side(OUTPUT, x)?])
}
