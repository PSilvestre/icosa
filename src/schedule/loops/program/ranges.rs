//! The ranges of a scan as short as the context allows.
use super::context::Context;
use super::{LoopRange, all, condition, either};
use crate::algebra::{Condition, Floor};
use crate::name::Var;
use crate::solver::Formula;
use crate::{Affine, Result};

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
        self.unguarded(kept.into_iter().map(|member| member.range).collect())
    }

    /// `ranges`, where each two whose union is one range are that range.
    pub(super) fn connected(&self, x: Var, mut ranges: Vec<LoopRange>) -> Result<Vec<LoopRange>> {
        let mut i = 0;
        while i < ranges.len() {
            let mut joined = None;
            for j in i + 1..ranges.len() {
                if let Some(range) = self.connect(x, &ranges[i], &ranges[j])? {
                    joined = Some((j, range));
                    break;
                }
            }
            let Some((j, range)) = joined else {
                i += 1;
                continue;
            };
            // The longer range can meet one that the shorter one missed.
            ranges.remove(j);
            ranges[i] = range;
            i = 0;
        }
        Ok(ranges)
    }

    /// The range that holds the values of `a` and `b` and no others, if there is one. It keeps the
    /// bounds and guards of each that hold in the other.
    fn connect(&self, x: Var, a: &LoopRange, b: &LoopRange) -> Result<Option<LoopRange>> {
        if (&a.phase, &a.step) != (&b.phase, &b.step) {
            return Ok(None);
        }
        let tests = |range: &LoopRange| range.tests(&Affine::variable(x));
        let mut wide = a.free();
        for (own, other) in [(a, tests(b)), (b, tests(a))] {
            for part in own.each() {
                if self.proves(&other, &tests(&part))? {
                    wide.lower.extend(part.lower);
                    wide.upper.extend(part.upper);
                    wide.guard.extend(part.guard);
                }
            }
        }
        if wide.lower.is_empty() || wide.upper.is_empty() {
            return Ok(None);
        }
        let mut either = tests(a);
        either.append(tests(b));
        let gap = tests(&wide).minus(&either)?;
        if self.allows(&gap)? {
            // Both can be empty where the joined range is not.
            let runs = either.project([x])?;
            let [row] = runs.clauses() else { return Ok(None) };
            if runs.has_locals() {
                return Ok(None);
            }
            if self.allows(&gap.and(&runs)?)? {
                return Ok(None);
            }
            wide.guard.extend(row.iter().cloned().map(condition));
        }
        self.drop_bounds(x, &mut wide)?;
        self.drop_guards(x, &mut wide)?;
        Ok(Some(wide))
    }

    /// `ranges`, where those that differ only in their guards are one if some guard always holds.
    fn unguarded(&self, ranges: Vec<LoopRange>) -> Result<Vec<LoopRange>> {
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
            if guards.len() > 1 && self.always(&either(&guards))? {
                joined.push(range);
                continue;
            }
            joined.extend(guards.into_iter().map(|guard| LoopRange { guard, ..range.clone() }));
        }
        Ok(joined)
    }

    /// `kept` with `next`, unless one of them contains it, and without the ranges inside `next`.
    fn insert(&self, kept: Vec<Member>, next: Member) -> Result<Vec<Member>> {
        for old in &kept {
            if self.proves(&next.tests, &old.tests)? {
                return Ok(kept);
            }
        }
        let mut rest = Vec::with_capacity(kept.len() + 1);
        for old in kept {
            if !self.proves(&old.tests, &next.tests)? {
                rest.push(old);
            }
        }
        rest.push(next);
        Ok(rest)
    }

    /// Whether every value of `x` in `range` is in `wide`.
    fn covers(&self, x: Var, wide: &LoopRange, range: &LoopRange) -> Result<bool> {
        let tests = |range: &LoopRange| range.tests(&Affine::variable(x));
        self.proves(&tests(range), &tests(wide))
    }

    /// `range` without the conditions that hold here. `None` if it is empty here.
    fn member(&self, x: Var, mut range: LoopRange) -> Result<Option<Member>> {
        if !range.guard.is_empty() {
            let guard = all(&range.guard);
            let Some(open) = self.open(&Formula::all([]), &guard)? else { return Ok(None) };
            range.guard = open.into_iter().map(condition).collect();
        }
        let tests = range.tests(&Affine::variable(x));
        Ok(self.allows(&tests)?.then_some(Member { range, tests }))
    }

    /// Remove each condition of `range` that holds wherever its bounds leave a value of `x`.
    pub(super) fn drop_guards(&self, x: Var, range: &mut LoopRange) -> Result<()> {
        if range.guard.is_empty() {
            return Ok(());
        }
        let guard = all(&range.guard);
        let bounds = LoopRange { guard: vec![], ..range.clone() };
        let bounds = bounds.tests(&Affine::variable(x));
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

impl LoopRange {
    /// The range without its bounds and guards.
    fn free(&self) -> Self {
        Self { lower: vec![], upper: vec![], guard: vec![], ..self.clone() }
    }

    /// One range for each bound and each guard, which has only that one.
    fn each(&self) -> impl Iterator<Item = Self> {
        let lower = self.lower.iter().map(|low| Self { lower: vec![low.clone()], ..self.free() });
        let upper = self.upper.iter().map(|high| Self { upper: vec![high.clone()], ..self.free() });
        let guard = self.guard.iter().map(|test| Self { guard: vec![test.clone()], ..self.free() });
        lower.chain(upper).chain(guard)
    }
}
