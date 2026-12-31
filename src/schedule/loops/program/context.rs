//! What the enclosing nodes already prove.
//!
//! | Question about tests | Answer |
//! |---|---|
//! | `allows` | Can they hold here? |
//! | `example`, `counterexample` | Where do they hold, or fail? |
//! | `proves` | Do they follow from the facts and other tests? A cheap yes, or no. |
//! | `open` | Which of them must the program still test? |
//!
//! `given_also`, `supposing`, `bound`, `within` and `enter` give the context further inside.
use super::{LoopNode, LoopRange, either, union};
use crate::algebra::Floor;
use crate::name::{Assignment, Var};
use crate::solver::{Atom, Clause, Formula, known};
use crate::{Affine, Int, Result};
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

/// The values of `point` as text.
pub(super) fn example(point: &Assignment) -> String {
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
            LoopNode::Scan { index, ranges, .. } => self.within(index.var(), ranges, None),
            LoopNode::If { any, .. } => self.supposing(&either(any)),
            _ => Ok(self.clone()),
        }
    }

    /// The context where `tests` hold, as far as it stays small: two disjunctions would multiply.
    pub(super) fn supposing(&self, tests: &Formula) -> Result<Self> {
        if tests.clauses().len() > 1 && self.has_cases() {
            return Ok(self.clone());
        }
        self.given_also(tests)
    }

    /// The tests that all hold.
    pub(super) fn facts(&self) -> impl Iterator<Item = &Atom> {
        self.facts.clauses().iter().flatten()
    }

    /// One of these clauses holds.
    pub(super) fn cases(&self) -> &[Clause] {
        self.cases.clauses()
    }

    /// Values that agree with everything here.
    pub(super) fn sample(&self) -> Result<Assignment> {
        let all = if self.has_cases() { &self.facts.and(&self.cases)? } else { &self.facts };
        Ok(all.sample()?.unwrap_or_default())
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
    pub(super) fn reduced(&self, tests: &Formula) -> Formula {
        reduced(tests, &self.values)
    }

    /// Whether the facts and `tests` prove the tests of `row`. Both are reduced. `false` can also
    /// mean that the cases would decide.
    pub(super) fn proves(&self, tests: &Formula, row: &Clause) -> Result<bool> {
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
}
