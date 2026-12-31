//! Which copies of its body replace a loop.
use super::context::Context;
use super::cuts::Cut;
use super::{LoopIndex, LoopNode, LoopRange, text};
use crate::algebra::{Floor, Side};
use crate::name::Var;
use crate::{Affine, Int, Result, invalid};
use num_integer::Integer;
use num_traits::{One, ToPrimitive};

/// Indices that no level has. Nodes side by side share them.
#[derive(Clone, Copy)]
pub(super) struct Fresh(pub(super) usize);

impl Fresh {
    fn next(&mut self) -> Var {
        self.0 += 1;
        Side::Temporary.var(self.0 - 1)
    }
}

/// Quotients that have a name around the copies.
pub(super) struct Names<'a> {
    context: &'a Context,
    known: Vec<(Var, Floor)>,
}

impl<'a> Names<'a> {
    fn new(context: &'a Context) -> Self {
        Self { context, known: Vec::new() }
    }

    /// The value of `floor` as an affine form, which can read a new name.
    fn value(&mut self, floor: Floor, fresh: &mut Fresh) -> Result<Affine> {
        let floor = floor.reduced(false);
        if let Some(value) = self.context.exact(&floor)? {
            return Ok(value);
        }
        let known = self.known.iter().find(|(_, old)| *old == floor).map(|(x, _)| *x);
        Ok(Affine::variable(known.unwrap_or_else(|| {
            let x = fresh.next();
            self.known.push((x, floor));
            x
        })))
    }

    /// The smallest value from the lower bound `bound` on that has the phase of `range`.
    fn first(&mut self, range: &LoopRange, bound: &Floor, fresh: &mut Fresh) -> Result<Affine> {
        let Floor { numerator, divisor } = bound;
        let LoopRange { phase, step, .. } = range;
        let numerator = numerator.clone() - phase.clone() * divisor.clone();
        let quotient = self.value(Floor::ceiling(numerator, divisor.clone() * step), fresh)?;
        Ok(phase.clone() + quotient * step.clone())
    }

    /// The context where the names have their values.
    pub(super) fn define(&self) -> Result<Context> {
        let bound = |context: Context, (x, floor): &(Var, Floor)| context.bound(*x, floor);
        self.known.iter().try_fold(self.context.clone(), bound)
    }

    pub(super) fn bind(self, nodes: Vec<LoopNode>) -> Vec<LoopNode> {
        if nodes.is_empty() {
            return nodes;
        }
        self.known.into_iter().rev().fold(nodes, |body, (x, value)| {
            vec![LoopNode::Let { index: LoopIndex::of(x), value, body }]
        })
    }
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
    context.drop_bounds(x, &mut all)?;
    Ok(all)
}

/// A loop over blocks of iterations.
pub(super) struct Blocks {
    /// The values of the index.
    range: LoopRange,
    /// The bounds of the values that lie in blocks.
    cut: Cut,
    /// The number of a block, and its values.
    number: Var,
    numbers: LoopRange,
    /// The value of the index in the first copy of a block.
    first: Affine,
}

impl Blocks {
    /// The blocks of `by` iterations of an index with `ranges`, which have the same bounds. They
    /// start at the first iteration, or at multiples if they are `aligned`.
    pub(super) fn new<'c>(
        x: Var,
        ranges: &[LoopRange],
        (by, aligned): (u32, bool),
        context: &'c Context,
        fresh: &mut Fresh,
    ) -> Result<(Names<'c>, Self)> {
        let range = merged(x, ranges, context)?;
        let mut names = Names::new(context);
        let stride = &range.step * Int::from(by);
        let start = match range.lower.as_slice() {
            [bound] if !aligned => Some(names.first(&range, bound, fresh)?),
            _ => None,
        };
        let origin = start.clone().unwrap_or_else(|| range.phase.clone());
        // The values of block `q` start at `origin + stride*q`.
        let limit = |Floor { numerator, divisor }: &Floor, offset: Int| {
            let start = origin.clone() + Affine::constant(offset);
            let numerator = numerator.clone() - start * divisor.clone();
            Floor { numerator, divisor: divisor * &stride }
        };
        let lower = match start {
            Some(_) => vec![Affine::default().into()],
            None => range.lower.iter().map(|b| limit(b, Int::ZERO)).collect(),
        };
        let last = &range.step * Int::from(by - 1);
        let upper: Vec<_> = range.upper.iter().map(|b| limit(b, last.clone())).collect();
        let value = |q: Affine| origin.clone() + q * stride.clone();
        let mut cut = Cut::default();
        for Floor { numerator, divisor } in &lower {
            let first = names.value(Floor::ceiling(numerator.clone(), divisor.clone()), fresh)?;
            cut.lower.push((value(first)).into());
        }
        for bound in &upper {
            let next = names.value(bound.clone(), fresh)? + Affine::constant(1);
            cut.upper.push((value(next) - Affine::constant(1)).into());
        }
        let numbers = LoopRange {
            guard: range.guard.clone(),
            lower: lower.into_iter().map(|b| b.reduced(true)).collect(),
            upper: upper.into_iter().map(|b| b.reduced(false)).collect(),
            phase: Affine::default(),
            step: Int::one(),
        };
        let number = fresh.next();
        let first = value(Affine::variable(number));
        Ok((names, Self { range, cut, number, numbers, first }))
    }

    /// The index of the loop over blocks, and its values.
    pub(super) fn numbers(&self) -> (Var, &[LoopRange]) {
        (self.number, std::slice::from_ref(&self.numbers))
    }

    /// Where the values that lie in blocks start and stop.
    pub(super) fn cut(&self) -> &Cut {
        &self.cut
    }

    /// The values of the index, also those outside the blocks.
    pub(super) fn values(&self) -> &[LoopRange] {
        std::slice::from_ref(&self.range)
    }

    /// The value of the index in copy `c` of a block.
    pub(super) fn value(&self, c: u32) -> Affine {
        self.first.clone() + Affine::constant(&self.range.step * Int::from(c))
    }

    /// The values of the index that lie in blocks.
    pub(super) fn covered(&self) -> LoopRange {
        let Cut { lower, upper, .. } = self.cut.clone();
        LoopRange { lower, upper, ..self.range.clone() }
    }
}

/// One copy for each value of an index that can have a constant number of values.
pub(super) struct Flat {
    step: Int,
    /// The value of the index in the first copy. It need not be one of the loop.
    first: Affine,
    count: usize,
}

impl Flat {
    /// The copies for an index with `ranges`, which have the same bounds.
    pub(super) fn new<'c>(
        x: Var,
        ranges: &[LoopRange],
        context: &'c Context,
        fresh: &mut Fresh,
    ) -> Result<(Names<'c>, Self)> {
        let range = merged(x, ranges, context)?;
        let tests = range.tests(&Affine::variable(x));
        let mut best: Option<(Int, Affine, Names)> = None;
        for bound in &range.lower {
            let mut names = Names::new(context);
            let first = names.first(&range, bound, fresh)?;
            let offset = Affine::variable(x) - first.clone();
            if let Some(last) = names.define()?.greatest(&tests, &offset)?
                && best.as_ref().is_none_or(|(least, ..)| last < *least)
            {
                best = Some((last, first, names));
            }
        }
        let Some((last, first, names)) = best else {
            let head = text::scan(LoopIndex::of(x), &[range]);
            return Err(invalid(format!("no constant bounds the iterations to copy of `{head}`")));
        };
        let count = (last.div_floor(&range.step) + 1).to_usize().unwrap_or(usize::MAX);
        Ok((names, Self { step: range.step, first, count }))
    }

    /// The value of the index in each copy.
    pub(super) fn values(&self) -> impl ExactSizeIterator<Item = Affine> {
        let value = |c| self.first.clone() + Affine::constant(&self.step * Int::from(c));
        (0..self.count).map(value)
    }
}
