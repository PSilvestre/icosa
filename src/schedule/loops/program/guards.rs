//! Nodes that run only where a test holds.
use super::context::Context;
use super::{LoopIndex, LoopNode, all};
use crate::algebra::{Condition, Floor, Side};
use crate::name::Var;
use crate::solver::{Atom, Clause, Formula};
use crate::{Affine, Cap, Error, Int, Result, Test};
use std::collections::BTreeMap;

/// The bounds that give each floor its value.
pub(super) fn defined(floors: &[Floor]) -> Formula {
    let bounds = floors.iter().zip(0..).flat_map(|(floor, k)| floor.bounds(Side::Output.var(k)));
    Formula::all(bounds)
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

impl Context {
    /// `nodes`, if one of the conjunctions `any` holds. Each one reads its own floors. Nothing if
    /// all of them are impossible here, and `nodes` alone if they need no test.
    pub(super) fn guarded(
        &self,
        any: impl IntoIterator<Item = (Vec<Floor>, Formula)>,
        nodes: Vec<LoopNode>,
    ) -> Result<Vec<LoopNode>> {
        Ok(match self.verdict(any)? {
            Verdict::Never => vec![],
            Verdict::Always => nodes,
            Verdict::Open(slots, any) => vec![slots.bind(LoopNode::If { any, body: nodes })],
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
            let defined = defined(&floors);
            match self.open(&defined, &tests)? {
                None => {}
                Some(row) if row.is_empty() => return Ok(Verdict::Always),
                Some(row) => open.push(Open { defined, row, floors }),
            }
        }
        if open.is_empty() {
            return Ok(Verdict::Never);
        }
        if open.len() > 1 {
            let mut any = Formula::default();
            for Open { defined, row, floors } in &open {
                let floors = Side::Output.vars(floors.len());
                any.append(defined.and(&Formula::all(row.iter().cloned()))?.project(floors)?);
            }
            if self.always(&any)? {
                return Ok(Verdict::Always);
            }
        }
        let mut slots = Slots::default();
        let mut any: Vec<Vec<Condition>> = Vec::new();
        for Open { row, floors, .. } in &open {
            let row = slots.place(row, floors)?;
            if !any.iter().any(|weaker| implies(&row, weaker)) {
                any.retain(|stronger| !implies(stronger, &row));
                any.push(row);
            }
        }
        Ok(Verdict::Open(slots, any))
    }
}

/// Whether each condition of `weaker` is one of `stronger`, or one of its bounds with some slack.
fn implies(stronger: &[Condition], weaker: &[Condition]) -> bool {
    weaker.iter().all(|weak| {
        stronger.iter().any(|strong| {
            let slack = weak.form.clone() - strong.form.clone();
            let fits = |slack: &Int| match weak.test {
                Test::Nonnegative => *slack >= Int::ZERO,
                _ => *slack == Int::ZERO,
            };
            strong.test == weak.test && slack.value().is_some_and(fits)
        })
    })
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
