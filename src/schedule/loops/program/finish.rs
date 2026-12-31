//! Shorter nodes with the same calls.
use super::{Context, Indices, LoopIndex, LoopNode, LoopRange, whole};
use crate::algebra::{Condition, Floor, Side};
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

fn indices(all: Vec<Indices>, constants: &Constants) -> Vec<Indices> {
    let case = |(tests, values): (Vec<Condition>, Vec<Affine>)| {
        let values = values.iter().map(|value| value.replace(&known(constants))).collect();
        (conditions(tests, constants), values)
    };
    let replaced = |i: Indices| Indices { cases: i.cases.into_iter().map(case).collect(), ..i };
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
            LoopNode::Mark { name, level, indices: old, body } => {
                let (indices, body) = (indices(old, constants), substituted(body, constants));
                out.push(LoopNode::Mark { name, level, indices, body });
            }
            LoopNode::Call { name, arity, indices: old } => {
                out.push(LoopNode::Call { name, arity, indices: indices(old, constants) });
            }
            LoopNode::Launch { .. } => out.push(node),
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
        if matches!(index, LoopIndex::Coordinate(_)) || outer(&body).contains(&index) {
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

impl LoopNode {
    /// Call `visit` with each form that the node itself reads.
    fn forms(&self, visit: &mut impl FnMut(&Affine)) {
        match self {
            LoopNode::Let { value, .. } => visit(&value.numerator),
            LoopNode::If { any, .. } | LoopNode::Assume { any, .. } => {
                any.iter().flatten().for_each(|test| visit(&test.form));
            }
            LoopNode::Scan { ranges, .. } => {
                for range in ranges {
                    range.guard.iter().for_each(|test| visit(&test.form));
                    range.lower.iter().chain(&range.upper).for_each(|b| visit(&b.numerator));
                    visit(&range.phase);
                }
            }
            LoopNode::Mark { indices, .. }
            | LoopNode::Call { indices, .. }
            | LoopNode::Launch { indices, .. } => {
                for (tests, values) in indices.iter().flat_map(|i| &i.cases) {
                    let tests = tests.iter().map(|test| &test.form);
                    tests.for_each(&mut *visit);
                    values.iter().for_each(&mut *visit);
                }
            }
        }
    }
}

/// The indices that `nodes` read and do not bind.
pub(in crate::schedule::loops) fn outer(nodes: &[LoopNode]) -> BTreeSet<LoopIndex> {
    let mut read = BTreeSet::new();
    for node in nodes {
        let mut inner = outer(node.body());
        if let LoopNode::Let { index, .. } | LoopNode::Scan { index, .. } = node {
            inner.remove(index);
        }
        read.append(&mut inner);
        node.forms(&mut |form: &Affine| read.extend(LoopIndex::terms(form).map(|(x, _)| x)));
        match node {
            LoopNode::Call { arity, .. } => {
                read.extend(Side::Input.vars(*arity).map(LoopIndex::of));
            }
            LoopNode::Launch { arguments, .. } => read.extend(arguments),
            _ => {}
        }
    }
    read.retain(|x| !matches!(x, LoopIndex::Parameter(_)));
    read
}

impl LoopNode {
    /// The parameters that `nodes` read.
    pub fn parameters(nodes: &[Self]) -> BTreeSet<Name> {
        let mut names = BTreeSet::new();
        for node in nodes {
            node.forms(&mut |form| names.extend(form.parameters().map(|(name, _)| name)));
            names.append(&mut Self::parameters(node.body()));
        }
        names
    }
}

/// Whether no range has a guard or two bounds on one side.
fn is_tight(nodes: &[LoopNode]) -> bool {
    nodes.iter().all(|node| {
        let tight = |r: &LoopRange| r.guard.is_empty() && r.lower.len() < 2 && r.upper.len() < 2;
        is_tight(node.body())
            && !matches!(node, LoopNode::Scan { ranges, .. } if !ranges.iter().all(tight))
    })
}

impl Context {
    /// Remove each bound and guard that the other bounds of its range and the enclosing nodes prove.
    pub(super) fn tighten(&self, nodes: &mut [LoopNode]) -> Result<()> {
        if is_tight(nodes) {
            return Ok(());
        }
        for node in nodes {
            match node {
                LoopNode::Let { index, value, body } => {
                    self.bound(index.var(), value)?.tighten(body)?;
                }
                LoopNode::Scan { index, ranges, body, .. } => {
                    for range in &mut *ranges {
                        self.shorten(index.var(), range)?;
                    }
                    // A guard makes the proofs inside shorter.
                    self.within(index.var(), ranges, None)?.tighten(body)?;
                    for range in ranges {
                        self.loosen(index.var(), range)?;
                    }
                }
                _ => node.body_mut().map_or(Ok(()), |body| self.tighten(body))?,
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
