//! What the searches of one affine solve share: the options, the budget and the limits.
use super::AffineOptions;
use crate::{Cap, Error, Limit, Result, Work, runtime};

/// The nesting of rows and components in a component search.
pub(super) const DEPTH: usize = 64;

/// Whether [`Solver::budget`] ran out.
pub(super) fn is_spent(error: &Error) -> bool {
    error.hit_cap(&[
        Cap::AffineRows,
        Cap::AffineRankBranches,
        Cap::ComponentDirections,
        Cap::ClockFeasibilityChecks,
    ])
}

/// Whether another search can still settle the problem. The work of the request, cancellation
/// and the budget of the solve end every search.
pub(super) fn gives_way(error: &Error) -> bool {
    matches!(error, Error::Stalled | Error::Limit(Limit::Workspace { .. } | Limit::Cap(_)))
        && !is_spent(error)
}

/// How a component search starts.
#[derive(Clone, Copy)]
pub(super) enum Start {
    /// With a scalar row that separates the components.
    Separate,
    /// With the loops that all statements share.
    Automatic,
    /// With fused components, after the dense model failed.
    Fallback,
}

/// What one component search may do.
#[derive(Clone, Copy)]
pub(super) struct Pass {
    /// Keep one inner order across the steps of a fixed axis, and move statements across cuts.
    pub(super) merge: bool,
    /// The dense model of the whole problem would fail again.
    pub(super) modelled: bool,
    /// No other attempt follows, so a dense model has no share of its own.
    pub(super) last: bool,
}

/// One affine solve. All attempts spend the same trial budget.
pub(super) struct Solver<'a> {
    pub(super) opts: &'a AffineOptions,
    pub(super) budget: usize,
    /// Carry as many required pieces as possible on each row.
    pub(super) carry: bool,
    /// Whether [`Pass::merge`] changed a component search. If not, a pass without it is the same.
    pub(super) merged: bool,
    /// The statements of the largest model that spent its share. It is not known to stall.
    pub(super) undecided: usize,
}

impl<'a> Solver<'a> {
    pub(super) fn new(opts: &'a AffineOptions, carry: bool) -> Self {
        Self { opts, budget: opts.budget, carry, merged: false, undecided: 0 }
    }

    /// Spend one unit of the budget on a sparse direction.
    pub(super) fn trial(&mut self) -> Result<()> {
        let left = self.budget.checked_sub(1);
        self.budget = left.ok_or(Error::cap(Cap::ComponentDirections))?;
        runtime::charge(Work::Direction, 1)
    }
}
