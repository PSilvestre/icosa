//! What the enclosing nodes already prove.
use super::copies::ceiling;
use super::{LoopIndex, LoopNode, LoopRange, all, condition, either, union};
use crate::algebra::{Condition, Floor, Side};
use crate::name::{Assignment, Var};
use crate::solver::{Atom, Clause, Formula, known};
use crate::{Affine, Cap, Error, Int, Result, Test};
use num_integer::Integer;
use num_traits::One;
use std::collections::BTreeMap;

/// What holds inside the enclosing nodes: all tests of `facts`, which have a common point, and
/// one clause of `cases`. A variable of `values` has that value, and the tests do not read it.
#[derive(Clone)]
pub(super) struct Context {
    values: BTreeMap<Var, Affine>,
    facts: Formula,
    cases: Formula,
    /// The cases of the parameters. Those of a scan join them until the next scan has its own.
    given: Formula,
}

impl Default for Context {
    fn default() -> Self {
        let all = Formula::all([]);
        Self { values: BTreeMap::new(), facts: all.clone(), cases: all.clone(), given: all }
    }
}

/// `tests` with `values` in place of their variables.
fn reduced(tests: &Formula, values: &BTreeMap<Var, Affine>) -> Formula {
    if values.is_empty() { tests.clone() } else { tests.replace(known(values)) }
}

/// The bounds that give each floor its value.
pub(super) fn defined(floors: &[Floor]) -> Formula {
    let bounds = floors.iter().zip(0..).flat_map(|(floor, k)| floor.bounds(Side::Output.var(k)));
    Formula::all(bounds)
}

/// One range of a scan with its tests here.
struct Member {
    range: LoopRange,
    tests: Formula,
}

/// One conjunction with tests that the context leaves open. `defined` gives its floors a value.
struct Open {
    defined: Formula,
    row: Clause,
    floors: Vec<Floor>,
}

/// What a test means here.
enum Verdict {
    Never,
    Always,
    Open(Slots, Vec<Vec<Condition>>),
}

/// The values of `point` as text.
fn example(point: &Assignment) -> String {
    let named = |x: Var| match x {
        Var::Input(k) => Some(format!("x{k}")),
        Var::Temporary(k) => Some(format!("t{k}")),
        Var::Parameter(name) => Some(name.to_string()),
        Var::Output(_) | Var::Local(_) => None,
    };
    let values = point.iter().filter_map(|(&x, value)| Some(format!("{} = {value}", named(x)?)));
    let values = values.collect::<Vec<_>>().join(", ");
    if values.is_empty() { "every point".into() } else { values }
}

impl Context {
    /// The context where the parameters satisfy `facts`, which has a point.
    pub(super) fn given(facts: &Formula) -> Self {
        let mut context = Self::default();
        match facts.clauses() {
            [_] => context.facts = facts.clone(),
            _ => (context.cases, context.given) = (facts.clone(), facts.clone()),
        }
        context
    }

    /// The context where `tests` hold too.
    pub(super) fn given_also(&self, tests: &Formula) -> Result<Self> {
        let mut context = self.clone();
        let tests = self.reduced(tests);
        match tests.clauses() {
            [_] => context.facts = self.facts.and(&tests)?,
            _ => context.cases = self.cases.and(&tests)?,
        }
        context.settled()
    }

    /// The context inside `node`.
    pub(super) fn enter(&self, node: &LoopNode) -> Result<Self> {
        match node {
            LoopNode::Let { index, value, .. } => self.bound(index.var(), value),
            LoopNode::Scan { index, ranges, .. } => self.within(index.var(), ranges, None),
            // Two disjunctions would multiply.
            LoopNode::If { any, .. } if any.len() == 1 || !self.has_cases() => {
                self.given_also(&either(any))
            }
            _ => Ok(self.clone()),
        }
    }

    /// Whether the clauses of `cases` differ from the facts.
    fn has_cases(&self) -> bool {
        self.cases.clauses().len() > 1
    }

    /// The same context, where a single case is a fact.
    fn settled(mut self) -> Result<Self> {
        if let [case] = self.cases.clauses()
            && !case.is_empty()
        {
            self.facts = self.facts.and(&self.cases)?;
            self.cases = Formula::all([]);
        }
        Ok(self)
    }

    /// The context without what it says about `x`.
    fn without(&self, x: Var) -> Result<Self> {
        let mut context = self.clone();
        if context.values.remove(&x).is_some() {
            return Ok(context);
        }
        // A value that reads `x` becomes a test, which outlives it.
        let stale: Vec<_> = context.values.extract_if(.., |_, value| value.contains(x)).collect();
        let equal = stale.into_iter().map(|(y, value)| Atom::eq(Affine::variable(y) - value));
        let equal: Clause = equal.collect();
        if !equal.is_empty() {
            context.facts = context.facts.and(&Formula::all(equal))?;
        }
        for tests in [&mut context.facts, &mut context.cases] {
            if tests.names().contains(&x) {
                *tests = std::mem::take(tests).project([x])?;
            }
        }
        Ok(context)
    }

    /// The context where `x` is `floor`. An older value of `x` goes.
    pub(super) fn bound(&self, x: Var, floor: &Floor) -> Result<Self> {
        let mut context = self.without(x)?;
        if let Some(value) = floor.exact() {
            return context.within(x, &[], Some(&value));
        }
        let bounds = context.reduced(&Formula::all(floor.bounds(x)));
        context.facts = context.facts.and(&bounds)?;
        Ok(context)
    }

    /// `form` with the known values in it.
    pub(super) fn replaced(&self, form: &Affine) -> Affine {
        form.replace(&known(&self.values))
    }

    /// What the context says about the variables of `tests`, together with them.
    fn joint(&self, tests: &Formula) -> Result<Formula> {
        let tests = self.reduced(tests);
        let cases = self.cases.clauses().iter().flatten();
        let several = self.has_cases();
        let read = tests.clauses().iter().flatten().chain(cases.filter(|_| several));
        let facts = self.facts.near(read).and(&tests)?;
        if several { facts.and(&self.cases) } else { Ok(facts) }
    }

    /// Whether `tests` can hold here.
    pub(super) fn allows(&self, tests: &Formula) -> Result<bool> {
        if self.has_cases() {
            return self.joint(tests)?.feasible();
        }
        let tests = self.reduced(tests);
        self.facts.near(tests.clauses().iter().flatten()).intersects(&tests)
    }

    /// Values where `tests` hold.
    pub(super) fn example(&self, tests: &Formula) -> Result<Option<String>> {
        Ok(self.joint(tests)?.sample()?.map(|point| example(&point)))
    }

    /// Values where `tests` do not hold.
    pub(super) fn counterexample(&self, tests: &Formula) -> Result<Option<String>> {
        self.example(&Formula::all([]).minus(&self.reduced(tests))?)
    }

    /// The greatest value of `form` where `tests` hold, if a constant bounds it. Zero if they
    /// never hold.
    pub(super) fn greatest(&self, tests: &Formula, form: &Affine) -> Result<Option<Int>> {
        let form = self.replaced(form);
        let bounds = self.joint(tests)?.image_bounds(&form)?;
        Ok(bounds.map_or(Some(Int::ZERO), |bounds| bounds.max))
    }

    /// The iterations of `range` in some run of the loop, and the values around it.
    pub(super) fn iterations(&self, x: Var, range: &LoopRange) -> Result<Option<(Int, String)>> {
        let mut points = self.facts.clone();
        if self.has_cases() {
            points = points.and(&self.cases)?;
        }
        let mut point = points.sample()?.unwrap_or_default();
        let tests = self.reduced(&range.tests(&Affine::variable(x)));
        for y in tests.names().into_iter().filter(|&y| y != x) {
            point.entry(y).or_default();
        }
        let at = |y: Var| {
            if y == x || y.is_local() {
                Affine::variable(y)
            } else {
                Affine::constant(point.get(&y).cloned().unwrap_or_default())
            }
        };
        let bounds = tests.replace(at).image_bounds(&Affine::variable(x))?;
        let Some(bounds) = bounds else { return Ok(Some((Int::ZERO, example(&point)))) };
        let ends = bounds.max.zip(bounds.min);
        let count = |(last, first): (Int, Int)| (last - first).div_floor(&range.step) + 1;
        Ok(ends.map(|ends| (count(ends), example(&point))))
    }

    /// The context where `x` has a value of `ranges`, or the value `equal`. No range gives no test.
    pub(super) fn within(
        &self,
        x: Var,
        ranges: &[LoopRange],
        equal: Option<&Affine>,
    ) -> Result<Self> {
        let cases = union(ranges, x);
        // Only a test that every range states holds in the whole body.
        let stated = |atom: &&Atom| cases.clauses().iter().all(|row| row.contains(atom));
        let common = cases.clauses().iter().take(1).flatten().filter(stated).cloned();
        let mut values = self.values.clone();
        values.extend(equal.map(|value| (x, self.replaced(value))));
        let facts = self.facts.and(&reduced(&Formula::all(common), &values))?;
        let several = ranges.len() > 1;
        let cases =
            if several { self.given.and(&reduced(&cases, &values))? } else { self.cases.clone() };
        let mut context = Self { values, facts, cases, given: self.given.clone() }.settled()?;
        let found = context.facts.values();
        if !found.is_empty() {
            for value in context.values.values_mut() {
                *value = value.replace(&known(&found));
            }
            for tests in [&mut context.facts, &mut context.cases, &mut context.given] {
                *tests = tests.replace(known(&found));
            }
            context.values.extend(found);
        }
        Ok(context)
    }

    /// The same tests here, without the variables that have a value.
    fn reduced(&self, tests: &Formula) -> Formula {
        reduced(tests, &self.values)
    }

    /// Whether the tests of `row` hold wherever `tests` do. Both are reduced.
    fn proves(&self, tests: &Formula, row: &Clause) -> Result<bool> {
        let facts = self.facts.near(tests.clauses().iter().flatten().chain(row)).and(tests)?;
        Ok(facts.prune(row, &BTreeMap::new())?.is_some_and(|open| open.is_empty()))
    }

    /// The tests of `tests` that the context does not prove where `more` holds. `None` if they
    /// cannot hold.
    pub(super) fn open(&self, more: &Formula, tests: &Formula) -> Result<Option<Clause>> {
        let [row] = tests.clauses() else { return Ok(None) };
        let reduced = self.reduced(tests);
        let read = more.clauses().iter().chain(reduced.clauses()).flatten();
        let facts = self.facts.near(read.clone()).and(more)?;
        match facts.prune(row, &self.values)? {
            Some(row) if !row.is_empty() && self.has_cases() => {
                let facts = self.facts.near(read.chain(self.cases.clauses().iter().flatten()));
                facts.and(more)?.and(&self.cases)?.prune(&row, &self.values)
            }
            open => Ok(open),
        }
    }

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
            let facts = self.facts.clauses().iter().flatten();
            let facts = facts.filter(|fact| fact.1 == Test::Nonnegative);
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
            ([first], _) => ceiling(first.numerator.clone(), first.divisor.clone()),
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

    /// Whether every value of `other` is in the range `wide`. Disjoint ranges do not contain each
    /// other.
    fn contains(&self, wide: &Member, other: &Member) -> Result<bool> {
        let [row] = wide.tests.clauses() else { return Ok(false) };
        self.proves(&other.tests, row)
    }

    /// `kept` with `next`, unless one of them contains it, and without the ranges inside `next`.
    fn insert(&self, kept: Vec<Member>, next: Member) -> Result<Vec<Member>> {
        for old in &kept {
            if self.contains(old, &next)? {
                return Ok(kept);
            }
        }
        let mut rest = Vec::with_capacity(kept.len() + 1);
        for old in kept {
            if !self.contains(&next, &old)? {
                rest.push(old);
            }
        }
        rest.push(next);
        Ok(rest)
    }

    /// Whether every value of `x` in `range` is in `wide`.
    pub(super) fn covers(&self, x: Var, wide: &LoopRange, range: &LoopRange) -> Result<bool> {
        let tests = |range: &LoopRange| self.reduced(&range.tests(&Affine::variable(x)));
        let wide = tests(wide);
        let [row] = wide.clauses() else { return Ok(false) };
        self.proves(&tests(range), row)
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

    /// An affine form that equals `floor` here: a tile index around a loop over its tile.
    pub(super) fn quotient(&self, floor: &Floor) -> Result<Option<Affine>> {
        let Floor { numerator, divisor } = floor;
        let is_index = |x: Var| matches!(x, Var::Input(_) | Var::Temporary(_) | Var::Parameter(_));
        for Atom(form, test) in self.facts.clauses().iter().flatten() {
            // From `numerator - divisor*index + offset >= 0`.
            let (offset, multiple) = (numerator.clone() - form.clone()).into_linear();
            let is_multiple =
                multiple.iter().all(|(x, c)| is_index(x) && c.is_multiple_of(divisor));
            if *test != Test::Nonnegative || multiple.value().is_some() || !is_multiple {
                continue;
            }
            let candidate =
                Floor { numerator: multiple + Affine::constant(offset), divisor: divisor.clone() };
            let Some(value) = candidate.exact() else { continue };
            let rest = numerator.clone() - value.clone() * divisor.clone();
            let bounds = Atom::remainder_bounds(rest, divisor.clone());
            if let [row] = self.reduced(&Formula::all(bounds)).clauses()
                && self.proves(&Formula::all([]), row)?
            {
                return Ok(Some(value));
            }
        }
        Ok(None)
    }

    /// `node`, if one of the conjunctions `any` holds. Each one reads its own floors. Nothing if
    /// all of them are impossible here, and `node` alone if they need no test.
    pub(super) fn guarded(
        &self,
        any: impl IntoIterator<Item = (Vec<Floor>, Formula)>,
        node: LoopNode,
    ) -> Result<Vec<LoopNode>> {
        Ok(match self.verdict(any)? {
            Verdict::Never => vec![],
            Verdict::Always => vec![node],
            Verdict::Open(slots, any) => vec![slots.bind(LoopNode::If { any, body: vec![node] })],
        })
    }

    /// `nodes`, which are only right where the parameters satisfy `facts`.
    pub(super) fn assuming(&self, facts: &Formula, nodes: Vec<LoopNode>) -> Result<Vec<LoopNode>> {
        if facts.clauses() == [Clause::new()] {
            return Ok(nodes);
        }
        let pieces = facts.explicit_pieces(&[], 0)?.into_iter();
        let any = pieces.map(|p| (p.floors().to_vec(), all(p.guards())));
        Ok(match self.verdict(any)? {
            Verdict::Open(slots, any) if !nodes.is_empty() => {
                vec![slots.bind(LoopNode::Assume { any, body: nodes })]
            }
            _ => nodes,
        })
    }

    fn verdict(&self, any: impl IntoIterator<Item = (Vec<Floor>, Formula)>) -> Result<Verdict> {
        let mut open = Vec::new();
        for (floors, tests) in any {
            let defined = self.reduced(&defined(&floors));
            match self.open(&defined, &tests)? {
                None => {}
                Some(row) if row.is_empty() => return Ok(Verdict::Always),
                Some(row) => open.push(Open { defined, row, floors }),
            }
        }
        if open.is_empty() {
            return Ok(Verdict::Never);
        }
        if self.settles(&open)? {
            return Ok(Verdict::Always);
        }
        let mut slots = Slots::default();
        let mut any = Vec::new();
        for Open { row, floors, .. } in &open {
            let row = slots.place(row, floors)?;
            if !any.contains(&row) {
                any.push(row);
            }
        }
        Ok(Verdict::Open(slots, any))
    }

    /// Whether each case proves one of several conjunctions. Different cases can prove different
    /// ones.
    fn settles(&self, open: &[Open]) -> Result<bool> {
        let cases = self.cases.clauses();
        if cases.len() < 2 || open.len() < 2 {
            return Ok(false);
        }
        for case in cases {
            let case = Formula::all(case.iter().cloned());
            let mut settled = false;
            for Open { defined, row, .. } in open {
                let row = self.reduced(&Formula::all(row.iter().cloned()));
                let [row] = row.clauses() else { continue };
                settled = settled || self.proves(&defined.and(&case)?, row)?;
            }
            if !settled {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

/// The floors that the conjunctions of one node read, each once and after those that it reads.
#[derive(Default)]
pub(super) struct Slots(Vec<Floor>);

impl Slots {
    /// The conditions of `row`, whose floors are positions in `floors`, on these slots.
    pub(super) fn place(&mut self, row: &[Atom], floors: &[Floor]) -> Result<Vec<Condition>> {
        let mut names = BTreeMap::new();
        let mut conditions = Vec::with_capacity(row.len());
        for Atom(form, test) in row {
            let form = self.form(form, floors, &mut names)?;
            conditions.push(Condition { form, test: test.clone() });
        }
        Ok(conditions)
    }

    fn form(
        &mut self,
        form: &Affine,
        floors: &[Floor],
        names: &mut BTreeMap<Var, Var>,
    ) -> Result<Affine> {
        for x in form.variables() {
            let Some(k) = Side::Output.index(x) else { continue };
            if names.contains_key(&x) {
                continue;
            }
            let numerator = self.form(&floors[k].numerator, floors, names)?;
            let floor = Floor { numerator, divisor: floors[k].divisor.clone() };
            let slot = self.0.iter().position(|old| *old == floor).unwrap_or(self.0.len());
            if slot == self.0.len() {
                self.0.push(floor);
            }
            let slot = u16::try_from(slot).map_err(|_| Error::cap(Cap::PresburgerExpansion))?;
            names.insert(x, Var::Output(slot));
        }
        Ok(form.rename(|x| names.get(&x).copied().unwrap_or(x)))
    }

    /// The same for `values`.
    pub(super) fn forms(&mut self, values: &[Affine], floors: &[Floor]) -> Result<Vec<Affine>> {
        let mut names = BTreeMap::new();
        values.iter().map(|value| self.form(value, floors, &mut names)).collect()
    }

    /// `node` inside a binding of each slot.
    pub(super) fn bind(self, node: LoopNode) -> LoopNode {
        self.0.into_iter().enumerate().rev().fold(node, |node, (k, value)| {
            let index = LoopIndex::of(Side::Output.var(k));
            LoopNode::Let { index, value, body: vec![node] }
        })
    }
}
