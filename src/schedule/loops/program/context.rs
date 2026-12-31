//! What the enclosing nodes already prove.
//!
//! | Question about tests | Answer |
//! |---|---|
//! | `allows`, `always` | Can they hold here? Do they hold everywhere here? |
//! | `example`, `counterexample` | Where do they hold, or fail? |
//! | `proves` | Do they follow from the facts and other tests? A cheap yes, or no. |
//! | `open` | Which of them must the program still test? |
//!
//! `replaced`, `exact`, `greatest` and `is_narrow` answer questions about forms. `given_also`,
//! `bound`, `equals`, `within` and `enter` give the context further inside.
use super::{LoopNode, LoopRange, either, union};
use crate::algebra::Floor;
use crate::name::{Assignment, Var};
use crate::solver::{Atom, Clause, Formula, known};
use crate::{Affine, Int, Result, Test};
use num_integer::Integer;
use std::collections::BTreeMap;

/// What holds inside the enclosing nodes: all tests of `facts`, which have a common point, and
/// one clause of `cases`. A variable of `values` has that value, and the tests do not read it.
///
/// The context can say less than what is true. Two sets of cases would multiply, so a scan over
/// several ranges replaces the cases of the scans around it, and an `If` with several clauses adds
/// none to others.
#[derive(Clone)]
pub(super) struct Context {
    values: BTreeMap<Var, Affine>,
    facts: Formula,
    cases: Formula,
    /// The cases of the parameters, which stay in every scan.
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
        if let [_] = facts.clauses() {
            context.facts = facts.clone();
        } else {
            context.cases = facts.clone();
            context.given = facts.clone();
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
            LoopNode::Scan { index, ranges, .. } => self.within(index.var(), ranges),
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
        for tests in [&mut context.facts, &mut context.cases, &mut context.given] {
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
            return Ok(context.equals(x, &value));
        }
        let bounds = context.reduced(&Formula::all(floor.bounds(x)));
        context.facts = context.facts.and(&bounds)?;
        Ok(context)
    }

    /// `form` with the known values in place of their variables.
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

    /// The context where `x`, which it does not mention, has the value `value`.
    pub(super) fn equals(&self, x: Var, value: &Affine) -> Self {
        let value = self.replaced(value);
        debug_assert!(!value.contains(x), "the value of an index reads the index");
        let mut context = self.clone();
        context.values.insert(x, value);
        context
    }

    /// The context where `x` has a value of `ranges`.
    pub(super) fn within(&self, x: Var, ranges: &[LoopRange]) -> Result<Self> {
        let tests = union(ranges, x);
        // Only a test that every range states holds in the whole body.
        let stated = |atom: &&Atom| tests.clauses().iter().all(|row| row.contains(atom));
        let common = tests.clauses().iter().take(1).flatten().filter(stated).cloned();
        let mut context = self.clone();
        context.facts = context.facts.and(&self.reduced(&Formula::all(common)))?;
        if ranges.len() > 1 {
            context.cases = self.given.and(&self.reduced(&tests))?;
        }
        let mut context = context.settled()?;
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

    /// Whether `more`, one conjunction, holds wherever `tests` do. `false` can also mean that the
    /// proof needs several facts at once.
    pub(super) fn proves(&self, tests: &Formula, more: &Formula) -> Result<bool> {
        let (tests, more) = (self.reduced(tests), self.reduced(more));
        let [row] = more.clauses() else { return Ok(false) };
        let facts = self.facts.near(tests.clauses().iter().flatten().chain(row)).and(&tests)?;
        let Some(open) = facts.prune(row, &BTreeMap::new())? else { return Ok(false) };
        if open.is_empty() || !self.has_cases() {
            return Ok(open.is_empty());
        }
        Ok(!self.allows(&tests.minus(&Formula::all(open))?)?)
    }

    /// Whether `tests` hold everywhere here.
    pub(super) fn always(&self, tests: &Formula) -> Result<bool> {
        Ok(self.counterexample(tests)?.is_none())
    }

    /// Whether `low` and `high` and one fact show that a progression with this step has at most
    /// one value between them.
    pub(super) fn is_narrow(&self, low: &Floor, high: &Floor, step: &Int) -> bool {
        let gap = high.numerator.clone() * low.divisor.clone()
            - low.numerator.clone() * high.divisor.clone();
        let gap = self.replaced(&gap);
        let room = &low.divisor * &high.divisor * step;
        let fits = |width: &Affine| width.value().is_some_and(|width| *width < room);
        let facts = self.facts.clauses().iter().flatten();
        let mut bounds = facts.filter(|fact| fact.1 == Test::Nonnegative);
        fits(&gap) || bounds.any(|fact| fits(&(fact.0.clone() + gap.clone())))
    }

    /// An affine form that equals `floor` here: a tile index around a loop over its tile.
    pub(super) fn exact(&self, floor: &Floor) -> Result<Option<Affine>> {
        if let Some(value) = floor.exact() {
            return Ok(Some(value));
        }
        let Floor { numerator, divisor } = floor;
        for Atom(form, test) in self.facts.clauses().iter().flatten() {
            // From `numerator - divisor*index + offset >= 0`.
            let (offset, multiple) = (numerator.clone() - form.clone()).into_linear();
            // The name of a quotient can have another value further inside.
            let lasts = |x: Var| !matches!(x, Var::Local(_) | Var::Output(_));
            let is_multiple = multiple.iter().all(|(x, c)| lasts(x) && c.is_multiple_of(divisor));
            if *test != Test::Nonnegative || !is_multiple {
                continue;
            }
            let value =
                Floor { numerator: multiple + Affine::constant(offset), divisor: divisor.clone() };
            let Some(value) = value.exact() else { continue };
            let rest = numerator.clone() - value.clone() * divisor.clone();
            let bounds = Formula::all(Atom::remainder_bounds(rest, divisor.clone()));
            if self.proves(&Formula::all([]), &bounds)? {
                return Ok(Some(value));
            }
        }
        Ok(None)
    }

    /// `tests` for some values that agree with everything here, as tests of `x` alone, and the
    /// text of these values.
    pub(super) fn sampled(&self, x: Var, tests: &Formula) -> Result<(Formula, String)> {
        let all = if self.has_cases() { &self.facts.and(&self.cases)? } else { &self.facts };
        let mut point = all.sample()?.unwrap_or_default();
        let tests = self.reduced(tests);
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
        Ok((tests.replace(at), example(&point)))
    }

    /// The tests of `tests` that the context does not prove where `more` holds. `None` if they
    /// cannot hold.
    pub(super) fn open(&self, more: &Formula, tests: &Formula) -> Result<Option<Clause>> {
        let [row] = tests.clauses() else { return Ok(None) };
        let (more, reduced) = (&self.reduced(more), self.reduced(tests));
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
}
