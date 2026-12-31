//! Shorter nodes with the same calls.
use super::{Context, LoopIndex, LoopNode, LoopRange, whole};
use crate::algebra::{Condition, Floor};
use crate::name::Var;
use crate::solver::known;
use crate::{Affine, Name, Result};
use num_integer::Integer;
use std::collections::{BTreeMap, BTreeSet};

/// The indices with a constant value.
type Constants = BTreeMap<Var, Affine>;

fn floor(Floor { numerator, divisor }: Floor, constants: &Constants) -> Floor {
    Floor { numerator: numerator.replace(&known(constants)), divisor }
}

fn conditions(all: Vec<Condition>, constants: &Constants) -> Vec<Condition> {
    let replaced = |c: Condition| Condition { form: c.form.replace(&known(constants)), ..c };
    all.into_iter().map(replaced).collect()
}

fn range(range: LoopRange, constants: &Constants) -> LoopRange {
    let floors = |bounds: Vec<Floor>| bounds.into_iter().map(|b| floor(b, constants)).collect();
    LoopRange {
        guard: conditions(range.guard, constants),
        lower: floors(range.lower),
        upper: floors(range.upper),
        phase: range.phase.replace(&known(constants)),
        step: range.step,
    }
}

/// `nodes` with the value of each constant index in place of the index. Only a coordinate keeps
/// its binding, because a call reads it.
pub(super) fn substituted(nodes: Vec<LoopNode>, constants: &Constants) -> Vec<LoopNode> {
    let mut out = Vec::with_capacity(nodes.len());
    for node in nodes {
        match node {
            LoopNode::Let { index, value, body } => {
                bind(index, floor(value, constants), body, constants, &mut out);
            }
            LoopNode::If { any, body } => {
                let any = any.into_iter().map(|all| conditions(all, constants)).collect();
                out.push(LoopNode::If { any, body: substituted(body, constants) });
            }
            LoopNode::Scan { index, level, parallel, count, ranges, body } => {
                let ranges = ranges.into_iter().map(|r| range(r, constants)).collect();
                let body = substituted(body, constants);
                out.push(LoopNode::Scan { index, level, parallel, count, ranges, body });
            }
            LoopNode::Assume { any, body } => {
                let any = any.into_iter().map(|all| conditions(all, constants)).collect();
                out.push(LoopNode::Assume { any, body: substituted(body, constants) });
            }
            LoopNode::Mark { name, level, body } => {
                out.push(LoopNode::Mark { name, level, body: substituted(body, constants) });
            }
            LoopNode::Call { .. } => out.push(node),
        }
    }
    out
}

fn bind(
    index: LoopIndex,
    value: Floor,
    body: Vec<LoopNode>,
    constants: &Constants,
    out: &mut Vec<LoopNode>,
) {
    let mut constants = constants.clone();
    let Some(constant) = value.numerator.value().map(|n| n.div_floor(&value.divisor)) else {
        constants.remove(&index.var());
        let body = substituted(body, &constants);
        if matches!(index, LoopIndex::Coordinate(_)) || reads(&body, index.var()) {
            out.push(LoopNode::Let { index, value, body });
        } else {
            out.extend(body);
        }
        return;
    };
    let constant = Affine::constant(constant);
    constants.insert(index.var(), constant.clone());
    let body = substituted(body, &constants);
    if matches!(index, LoopIndex::Coordinate(_)) {
        out.push(LoopNode::Let { index, value: whole(constant), body });
    } else {
        out.extend(body);
    }
}

/// Call `visit` with each form of `nodes`.
fn forms(nodes: &[LoopNode], visit: &mut impl FnMut(&Affine)) {
    for node in nodes {
        match node {
            LoopNode::Let { value, body, .. } => {
                visit(&value.numerator);
                forms(body, visit);
            }
            LoopNode::If { any, body } | LoopNode::Assume { any, body } => {
                any.iter().flatten().for_each(|test| visit(&test.form));
                forms(body, visit);
            }
            LoopNode::Mark { body, .. } => forms(body, visit),
            LoopNode::Scan { ranges, body, .. } => {
                for range in ranges {
                    range.guard.iter().for_each(|test| visit(&test.form));
                    range.lower.iter().chain(&range.upper).for_each(|b| visit(&b.numerator));
                    visit(&range.phase);
                }
                forms(body, visit);
            }
            LoopNode::Call { .. } => {}
        }
    }
}

fn reads(nodes: &[LoopNode], x: Var) -> bool {
    let mut found = false;
    forms(nodes, &mut |form: &Affine| found |= form.contains(x));
    found
}

impl LoopNode {
    /// The parameters that `nodes` read.
    pub fn parameters(nodes: &[Self]) -> BTreeSet<Name> {
        let mut names = BTreeSet::new();
        forms(nodes, &mut |form: &Affine| names.extend(form.parameters().map(|(name, _)| name)));
        names
    }
}

/// Whether no range has two bounds on one side.
fn is_tight(nodes: &[LoopNode]) -> bool {
    nodes.iter().all(|node| match node {
        LoopNode::Let { body, .. }
        | LoopNode::If { body, .. }
        | LoopNode::Assume { body, .. }
        | LoopNode::Mark { body, .. } => is_tight(body),
        LoopNode::Scan { ranges, body, .. } => {
            ranges.iter().all(|r| r.lower.len() < 2 && r.upper.len() < 2) && is_tight(body)
        }
        LoopNode::Call { .. } => true,
    })
}

impl Context {
    /// Remove each bound that the other bounds of its range and the enclosing nodes prove.
    pub(super) fn tighten(&self, nodes: &mut [LoopNode]) -> Result<()> {
        if is_tight(nodes) {
            return Ok(());
        }
        for node in nodes {
            match node {
                LoopNode::Let { index, value, body } => {
                    self.bound(index.var(), value)?.tighten(body)?;
                }
                LoopNode::If { body, .. }
                | LoopNode::Assume { body, .. }
                | LoopNode::Mark { body, .. } => self.tighten(body)?,
                LoopNode::Scan { index, ranges, body, .. } => {
                    for range in &mut *ranges {
                        self.shorten(index.var(), range)?;
                    }
                    self.within(index.var(), ranges, None)?.tighten(body)?;
                }
                LoopNode::Call { .. } => {}
            }
        }
        Ok(())
    }

    /// Remove each bound that the other bounds of `range` prove here.
    pub(super) fn shorten(&self, x: Var, range: &mut LoopRange) -> Result<()> {
        let sides: [fn(&mut LoopRange) -> &mut Vec<Floor>; 2] =
            [|range| &mut range.lower, |range| &mut range.upper];
        for side in sides {
            for i in (0..side(range).len()).rev() {
                if side(range).len() < 2 {
                    break;
                }
                let all = range.clone();
                side(range).remove(i);
                if !self.covers(x, &all, range)? {
                    *range = all;
                }
            }
        }
        Ok(())
    }
}
