//! Which copies of its body replace a loop.
use super::cuts::Cut;
use super::simplify::Context;
use super::{LoopIndex, LoopNode, LoopRange, whole};
use crate::algebra::Floor;
use crate::name::Var;
use crate::{Affine, Int, Result, invalid};
use num_integer::Integer;
use num_traits::{One, ToPrimitive};

/// Quotients that have a name around the copies.
#[derive(Default)]
pub(super) struct Names(Vec<(Var, Floor)>);

impl Names {
    /// The value of `floor` as an affine form, which can read a new name.
    fn value(&mut self, floor: Floor, fresh: &mut impl FnMut() -> Var) -> Affine {
        let floor = floor.reduced(false);
        if let Some(value) = floor.exact() {
            return value;
        }
        let known = self.0.iter().find(|(_, old)| *old == floor).map(|(x, _)| *x);
        Affine::variable(known.unwrap_or_else(|| {
            let x = fresh();
            self.0.push((x, floor));
            x
        }))
    }

    /// The smallest value from the lower bound `bound` on that has the phase of `range`.
    fn first(
        &mut self,
        range: &LoopRange,
        bound: &Floor,
        fresh: &mut impl FnMut() -> Var,
    ) -> Affine {
        let Floor { numerator, divisor } = bound;
        let LoopRange { phase, step, .. } = range;
        let numerator = numerator.clone() - phase.clone() * divisor.clone();
        let quotient = self.value(ceiling(numerator, divisor.clone() * step), fresh);
        phase.clone() + quotient * step.clone()
    }

    /// `context` where the names have their values.
    pub(super) fn define(&self, context: &Context) -> Result<Context> {
        let bound = |context: Context, (x, floor): &(Var, Floor)| context.bound(*x, floor);
        self.0.iter().try_fold(context.clone(), bound)
    }

    pub(super) fn bind(self, nodes: Vec<LoopNode>) -> Vec<LoopNode> {
        if nodes.is_empty() {
            return nodes;
        }
        self.0.into_iter().rev().fold(nodes, |body, (x, value)| {
            vec![LoopNode::Let { index: LoopIndex::of(x), value, body }]
        })
    }
}

/// `ceil(numerator / divisor)` as a floor.
fn ceiling(numerator: Affine, divisor: Int) -> Floor {
    Floor { numerator: numerator + Affine::constant(divisor.clone() - 1), divisor }
}

/// The least progression with the values of `ranges`, which have the same bounds.
fn merged(x: Var, ranges: &[LoopRange], context: &Context) -> Result<LoopRange> {
    let mut all = ranges[0].clone();
    for range in &ranges[1..] {
        let shift = range.phase.clone() - all.phase.clone();
        let shift = shift.iter().fold(shift.intercept().clone(), |d, (_, c)| d.gcd(c));
        all.step = all.step.gcd(&range.step).gcd(&shift);
    }
    if all.step.is_one() {
        all.phase = Affine::default();
    } else if let Some(phase) = all.phase.value() {
        all.phase = Affine::constant(phase.mod_floor(&all.step));
    }
    context.shorten(x, &mut all)?;
    Ok(all)
}

/// A loop over blocks of iterations.
pub(super) struct Blocks {
    pub(super) names: Names,
    /// The values of the index.
    pub(super) range: LoopRange,
    /// The values of the index that lie in blocks.
    pub(super) cut: Cut,
    /// The number of a block, and its values.
    pub(super) number: (Var, LoopRange),
    /// The value of the index in the first copy of a block.
    pub(super) first: Affine,
}

impl Blocks {
    /// The blocks of `by` iterations of an index with `ranges`, which have the same bounds. They
    /// start at the first iteration, or at multiples if they are `aligned`.
    pub(super) fn new(
        x: Var,
        ranges: &[LoopRange],
        (by, aligned): (u32, bool),
        context: &Context,
        fresh: &mut impl FnMut() -> Var,
    ) -> Result<Self> {
        let range = merged(x, ranges, context)?;
        let mut names = Names::default();
        let stride = &range.step * Int::from(by);
        let start = match range.lower.as_slice() {
            [bound] if !aligned => Some(names.first(&range, bound, fresh)),
            _ => None,
        };
        let origin = start.clone().unwrap_or_else(|| range.phase.clone());
        // The values of block `q` start at `origin + stride*q`.
        let limit = |Floor { numerator, divisor }: &Floor, offset: Int| {
            let start = origin.clone() + Affine::constant(offset);
            (numerator.clone() - start * divisor.clone(), divisor * &stride)
        };
        let floor = |(numerator, divisor)| Floor { numerator, divisor };
        let lower = match start {
            Some(_) => vec![(Affine::default(), Int::one())],
            None => range.lower.iter().map(|b| limit(b, Int::ZERO)).collect(),
        };
        let last = &range.step * Int::from(by - 1);
        let upper: Vec<_> = range.upper.iter().map(|b| floor(limit(b, last.clone()))).collect();
        let value = |q: Affine| origin.clone() + q * stride.clone();
        let mut cut = Cut::default();
        for (n, d) in &lower {
            let first = names.value(ceiling(n.clone(), d.clone()), fresh);
            cut.lower.push(whole(value(first)));
        }
        for bound in &upper {
            let next = names.value(bound.clone(), fresh) + Affine::constant(1);
            cut.upper.push(whole(value(next) - Affine::constant(1)));
        }
        let numbers = LoopRange {
            guard: range.guard.clone(),
            lower: lower.into_iter().map(floor).map(|b| b.reduced(true)).collect(),
            upper: upper.into_iter().map(|b| b.reduced(false)).collect(),
            phase: Affine::default(),
            step: Int::one(),
        };
        let number = fresh();
        let first = value(Affine::variable(number));
        Ok(Self { names, range, cut, number: (number, numbers), first })
    }
}

/// One copy for each value of an index that can have a constant number of values.
pub(super) struct Flat {
    pub(super) names: Names,
    /// The values of the index.
    pub(super) range: LoopRange,
    /// The value of the index in the first copy. It need not be one of the loop.
    pub(super) first: Affine,
    pub(super) count: usize,
}

impl Flat {
    /// The copies for an index with `ranges`, which have the same bounds.
    pub(super) fn new(
        x: Var,
        ranges: &[LoopRange],
        level: usize,
        context: &Context,
        fresh: &mut impl FnMut() -> Var,
    ) -> Result<Self> {
        let range = merged(x, ranges, context)?;
        let tests = range.tests(&Affine::variable(x));
        let mut best: Option<(Int, Affine, Names)> = None;
        for bound in &range.lower {
            let mut names = Names::default();
            let first = names.first(&range, bound, fresh);
            let offset = Affine::variable(x) - first.clone();
            if let Some(last) = names.define(context)?.greatest(&tests, &offset)?
                && best.as_ref().is_none_or(|(least, ..)| last < *least)
            {
                best = Some((last, first, names));
            }
        }
        let Some((last, first, names)) = best else {
            let (index, ranges) = (LoopIndex::of(x), vec![range]);
            let (parallel, count, body) = (false, None, vec![]);
            let node = LoopNode::Scan { index, level, parallel, count, ranges, body };
            let text = node.to_string();
            let head = text.trim_end_matches(':');
            return Err(invalid(format!("no constant bounds the iterations to copy of `{head}`")));
        };
        let count = (last.div_floor(&range.step) + 1).to_usize().unwrap_or(usize::MAX);
        Ok(Self { names, range, first, count })
    }
}
