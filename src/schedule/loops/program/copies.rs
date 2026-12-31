//! Copies of the body of a loop.
use super::cuts::{Cell, Cut};
use super::generate::{Generator, Scan, Scope, apart, bind};
use super::request::Site;
use super::simplify::Context;
use super::{LoopIndex, LoopNode, LoopRange, whole};
use crate::algebra::Floor;
use crate::name::Var;
use crate::solver::Formula;
use crate::{Affine, Int, Result, invalid};
use num_integer::Integer;
use num_traits::{One, ToPrimitive};

/// Quotients that have a name around the loops.
#[derive(Default)]
struct Names(Vec<(Var, Floor)>);

impl Names {
    /// The value of `floor` as an affine form, which can read a new name.
    fn value(&mut self, floor: Floor, generator: &mut Generator) -> Affine {
        let floor = floor.reduced(false);
        if let Some(value) = floor.exact() {
            return value;
        }
        let known = self.0.iter().find(|(_, old)| *old == floor).map(|(x, _)| *x);
        Affine::variable(known.unwrap_or_else(|| {
            let x = generator.fresh();
            self.0.push((x, floor));
            x
        }))
    }

    /// `scope` where the names have their values.
    fn define(&self, scope: &Scope) -> Result<Scope> {
        let mut scope = scope.clone();
        for (x, floor) in &self.0 {
            scope.context = scope.context.bound(*x, floor)?;
        }
        Ok(scope)
    }

    fn bind(self, nodes: Vec<LoopNode>) -> Vec<LoopNode> {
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

/// The smallest value from the lower bound `bound` on that has the phase of `range`.
fn first(range: &LoopRange, bound: &Floor, names: &mut Names, g: &mut Generator) -> Affine {
    let Floor { numerator, divisor } = bound;
    let LoopRange { phase, step, .. } = range;
    let numerator = numerator.clone() - phase.clone() * divisor.clone();
    let quotient = names.value(ceiling(numerator, divisor.clone() * step), g);
    phase.clone() + quotient * step.clone()
}

impl Generator {
    /// A loop over blocks of iterations, with a copy of the body for each iteration of a block.
    pub(super) fn unroll(
        &mut self,
        scan: &Scan,
        cell: &Cell,
        site: &Site,
        ranges: &[LoopRange],
        (by, aligned): (u32, bool),
        scope: &Scope,
    ) -> Result<Vec<LoopNode>> {
        let &Scan { x, level, .. } = scan;
        let range = &merged(x, ranges, &scope.context)?;
        let mut names = Names::default();
        let (step, stride) = (&range.step, &range.step * Int::from(by));
        let start = match range.lower.as_slice() {
            [bound] if !aligned => Some(first(range, bound, &mut names, self)),
            _ => None,
        };
        let origin = start.clone().unwrap_or_else(|| range.phase.clone());
        // The values of a block start at `origin + stride*q`.
        let ends = |bound: &Floor, last: Int| {
            let Floor { numerator, divisor } = bound;
            let form =
                numerator.clone() - (origin.clone() + Affine::constant(last)) * divisor.clone();
            (form, divisor * &stride)
        };
        let lower = match start {
            Some(_) => vec![(Affine::default(), Int::one())],
            None => range.lower.iter().map(|b| ends(b, Int::ZERO)).collect(),
        };
        let last = step * Int::from(by - 1);
        let upper: Vec<_> = range.upper.iter().map(|b| ends(b, last.clone())).collect();
        let start = |q: Affine| whole(origin.clone() + q * stride.clone());
        let mut cut = Cut::default();
        for (n, d) in &lower {
            cut.lower.push(start(names.value(ceiling(n.clone(), d.clone()), self)));
        }
        for (n, d) in &upper {
            let blocks = names.value(Floor { numerator: n.clone(), divisor: d.clone() }, self);
            let mut end = start(blocks + Affine::constant(1));
            end.numerator = end.numerator - Affine::constant(1);
            cut.upper.push(end);
        }
        let floor = |(numerator, divisor)| Floor { numerator, divisor };
        let block = LoopRange {
            guard: range.guard.clone(),
            lower: lower.into_iter().map(floor).map(|b| b.reduced(true)).collect(),
            upper: upper.into_iter().map(floor).map(|b| b.reduced(false)).collect(),
            phase: Affine::default(),
            step: Int::one(),
        };
        let scope = names.define(scope)?;
        let q = self.fresh();
        if !scope.context.allows(&block.tests(&Affine::variable(q)))? {
            // The loop is shorter than a block.
            let nodes = self.plain(scan, cell, &scope)?;
            let nodes = self.settle(
                nodes,
                &Site { context: &scope.context, ..site.clone() },
                Some(x),
                false,
            )?;
            return Ok(names.bind(nodes));
        }
        let [before, _, after] = apart(cell, &cut, x, &scope.context)?;
        let mut nodes = self.plain(scan, &before, &scope)?;
        let blocks = [block];
        let mut around = scope.clone();
        around.context = scope.context.within(q, &blocks, super::point(blocks.iter()))?;
        let mut copies = Vec::new();
        for c in 0..by {
            let value = origin.clone()
                + Affine::variable(q) * stride.clone()
                + Affine::constant(step * Int::from(c));
            let inner = around.bind(level, x, std::slice::from_ref(range), Some(&value))?;
            let body = self.lower(scan.active(cell), level + 1, &inner)?;
            if !body.is_empty() {
                copies.push(LoopNode::Let { index: LoopIndex::of(x), value: whole(value), body });
            }
        }
        if !copies.is_empty() {
            let loops = bind(q, level, blocks.to_vec(), copies, &scope.context)?;
            let inside = LoopRange { lower: cut.lower, upper: cut.upper, ..range.clone() };
            let tests = inside.tests(&Affine::variable(x));
            let site = Site { tests, context: &scope.context, ..site.clone() };
            nodes.extend(self.settle(loops, &site, Some(x), false)?);
        }
        nodes.extend(self.plain(scan, &after, &scope)?);
        Ok(names.bind(nodes))
    }

    /// A copy of the body for each value of the index.
    pub(super) fn flat(
        &mut self,
        scan: &Scan,
        cell: &Cell,
        site: &Site,
        ranges: &[LoopRange],
        scope: &Scope,
    ) -> Result<Vec<LoopNode>> {
        let &Scan { x, level, .. } = scan;
        let range = &merged(x, ranges, &scope.context)?;
        let tests = range.tests(&Affine::variable(x));
        let mut best: Option<(Int, Affine, Names)> = None;
        for bound in &range.lower {
            let mut names = Names::default();
            let first = first(range, bound, &mut names, self);
            let context = names.define(scope)?.context;
            let Some(last) = context.greatest(&tests, &(Affine::variable(x) - first.clone()))?
            else {
                continue;
            };
            if best.as_ref().is_none_or(|(least, ..)| last < *least) {
                best = Some((last, first, names));
            }
        }
        let Some((last, first, names)) = best else {
            let node = LoopNode::Scan {
                index: LoopIndex::of(x),
                level,
                parallel: false,
                count: None,
                ranges: vec![range.clone()],
                body: vec![],
            };
            let text = node.to_string();
            let head = text.trim_end_matches(':');
            return Err(invalid(format!("no constant bounds the iterations to copy of `{head}`")));
        };
        let count = last.div_floor(&range.step) + 1;
        self.spend(count.to_usize().unwrap_or(usize::MAX / 2))?;
        let scope = names.define(scope)?;
        let mut nodes = Vec::new();
        for c in num_iter(&count) {
            let value = first.clone() + Affine::constant(&range.step * c);
            let here: Vec<Formula> = ranges.iter().map(|range| range.tests(&value)).collect();
            let mut runs = false;
            for tests in &here {
                runs = runs || scope.context.allows(tests)?;
            }
            if !runs {
                continue;
            }
            let inner = scope.bind(level, x, ranges, Some(&value))?;
            let body = self.lower(scan.active(cell), level + 1, &inner)?;
            if !body.is_empty() {
                let node = LoopNode::Let { index: LoopIndex::of(x), value: whole(value), body };
                let any = here.into_iter().map(|tests| (vec![], tests));
                nodes.extend(scope.context.guarded(any, node)?);
            }
        }
        let site = Site { tests, context: &scope.context, ..site.clone() };
        Ok(names.bind(self.settle(nodes, &site, Some(x), true)?))
    }
}

/// The integers from zero up to `count`, which is excluded.
fn num_iter(count: &Int) -> impl Iterator<Item = Int> + use<> {
    (0..count.to_u64().unwrap_or(u64::MAX)).map(Int::from)
}
