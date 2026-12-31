//! The ranges of a scan as short as the context allows.
use super::context::Context;
use super::{LoopNode, LoopRange, all, condition, either};
use crate::algebra::{Condition, Floor};
use crate::name::Var;
use crate::solver::Formula;
use crate::{Affine, Result, Test};
use num_traits::One;

/// One range of a scan with its tests here.
struct Member {
    range: LoopRange,
    tests: Formula,
}

impl Context {
    /// The ranges of one scan over `x`, without proved conditions and without a range that is
    /// empty or inside another one. Of equal ranges the first stays.
    pub(super) fn distinct(
        &self,
        x: Var,
        ranges: impl IntoIterator<Item = LoopRange>,
    ) -> Result<Vec<LoopRange>> {
        let mut seen = Vec::new();
        for range in ranges {
            if !seen.contains(&range) {
                seen.push(range);
            }
        }
        let mut kept = Vec::new();
        for range in seen {
            if let Some(member) = self.member(x, range)? {
                kept = self.insert(kept, member)?;
            }
        }
        self.joined(kept.into_iter().map(|member| member.range).collect())
    }

    /// `ranges`, where those that differ only in their guards are one if some guard always holds.
    fn joined(&self, ranges: Vec<LoopRange>) -> Result<Vec<LoopRange>> {
        if ranges.len() < 2 || ranges.iter().all(|range| range.guard.is_empty()) {
            return Ok(ranges);
        }
        let mut groups: Vec<(LoopRange, Vec<Vec<Condition>>)> = Vec::new();
        for mut range in ranges {
            let guard = std::mem::take(&mut range.guard);
            match groups.iter_mut().find(|(old, _)| *old == range) {
                Some((_, guards)) => guards.push(guard),
                None => groups.push((range, vec![guard])),
            }
        }
        let mut joined = Vec::new();
        for (range, guards) in groups {
            if guards.len() > 1 && self.counterexample(&either(&guards))?.is_none() {
                joined.push(range);
                continue;
            }
            joined.extend(guards.into_iter().map(|guard| LoopRange { guard, ..range.clone() }));
        }
        Ok(joined)
    }

    /// Whether `range` can hold two values here.
    pub(super) fn repeats(&self, x: Var, range: &LoopRange) -> Result<bool> {
        let first = Affine::variable(x);
        let next = first.clone() + Affine::constant(range.step.clone());
        self.allows(&range.tests(&first).and(&range.tests(&next))?)
    }

    /// Whether the bounds and one fact show that `range` holds at most one value here.
    fn is_single(&self, range: &LoopRange) -> bool {
        let limit = |low: &Floor, high: &Floor| {
            let gap = high.numerator.clone() * low.divisor.clone()
                - low.numerator.clone() * high.divisor.clone();
            let gap = self.replaced(&gap);
            let below = |width: &Affine| {
                width.value().is_some_and(|width| *width < &low.divisor * &high.divisor)
            };
            let facts = self.facts().filter(|fact| fact.1 == Test::Nonnegative);
            below(&gap) || facts.map(|fact| fact.0.clone() + gap.clone()).any(|sum| below(&sum))
        };
        range.lower.iter().any(|low| range.upper.iter().any(|high| limit(low, high)))
    }

    /// A scan that never runs twice without its loop: the only value and the tests that it is
    /// there.
    pub(super) fn unrolled(&self, node: &mut LoopNode) -> Result<()> {
        let LoopNode::Scan { index, ranges, count: None, body, .. } = node else { return Ok(()) };
        let [range] = ranges.as_slice() else { return Ok(()) };
        let x = index.var();
        let value = match (range.lower.as_slice(), range.upper.as_slice()) {
            (_, [last]) => last.clone(),
            ([first], _) => Floor::ceiling(first.numerator.clone(), first.divisor.clone()),
            _ => return Ok(()),
        };
        if !range.step.is_one() || !self.is_single(range) {
            return Ok(());
        }
        let tests = range.tests(&Affine::variable(x));
        let Some(open) = self.bound(x, &value)?.open(&Formula::all([]), &tests)? else {
            return Ok(());
        };
        let mut body = std::mem::take(body);
        if !open.is_empty() {
            let any = vec![open.into_iter().map(condition).collect()];
            body = vec![LoopNode::If { any, body }];
        }
        *node = LoopNode::Let { index: *index, value, body };
        Ok(())
    }

    /// Whether the tests `wide` of one range hold where those of another one, `tests`, do.
    fn contains(&self, wide: &Formula, tests: &Formula) -> Result<bool> {
        let [row] = wide.clauses() else { return Ok(false) };
        self.proves(tests, row)
    }

    /// `kept` with `next`, unless one of them contains it, and without the ranges inside `next`.
    fn insert(&self, kept: Vec<Member>, next: Member) -> Result<Vec<Member>> {
        for old in &kept {
            if self.contains(&old.tests, &next.tests)? {
                return Ok(kept);
            }
        }
        let mut rest = Vec::with_capacity(kept.len() + 1);
        for old in kept {
            if !self.contains(&next.tests, &old.tests)? {
                rest.push(old);
            }
        }
        rest.push(next);
        Ok(rest)
    }

    /// Whether every value of `x` in `range` is in `wide`.
    fn covers(&self, x: Var, wide: &LoopRange, range: &LoopRange) -> Result<bool> {
        let tests = |range: &LoopRange| self.reduced(&range.tests(&Affine::variable(x)));
        self.contains(&tests(wide), &tests(range))
    }

    /// `range` without the conditions that hold here. `None` if it is empty here.
    fn member(&self, x: Var, mut range: LoopRange) -> Result<Option<Member>> {
        if !range.guard.is_empty() {
            let guard = all(&range.guard);
            let Some(open) = self.open(&Formula::all([]), &guard)? else { return Ok(None) };
            range.guard = open.into_iter().map(condition).collect();
        }
        let tests = self.reduced(&range.tests(&Affine::variable(x)));
        Ok(self.allows(&tests)?.then_some(Member { range, tests }))
    }

    /// Remove each condition of `range` that holds wherever its bounds leave a value of `x`.
    pub(super) fn drop_guards(&self, x: Var, range: &mut LoopRange) -> Result<()> {
        if range.guard.is_empty() {
            return Ok(());
        }
        let guard = all(&range.guard);
        let bounds = LoopRange { guard: vec![], ..range.clone() };
        let bounds = self.reduced(&bounds.tests(&Affine::variable(x)));
        if let Some(open) = self.open(&bounds, &guard)? {
            range.guard = open.into_iter().map(condition).collect();
        }
        Ok(())
    }

    /// Remove each bound that the other bounds of `range` prove here.
    pub(super) fn drop_bounds(&self, x: Var, range: &mut LoopRange) -> Result<()> {
        let sides: [fn(&mut LoopRange) -> &mut Vec<Floor>; 2] =
            [|range| &mut range.lower, |range| &mut range.upper];
        for side in sides {
            for i in (0..side(range).len()).rev() {
                if side(range).len() < 2 {
                    break;
                }
                let old = range.clone();
                side(range).remove(i);
                if !self.covers(x, &old, range)? {
                    *range = old;
                }
            }
        }
        Ok(())
    }
}
