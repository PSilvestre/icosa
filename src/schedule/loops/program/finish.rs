//! Shorter nodes with the same calls.
use super::{Context, LoopIndex, LoopNode, LoopRange, whole};
use crate::algebra::{Floor, Side};
use crate::name::Var;
use crate::solver::known;
use crate::{Affine, Name, Result};
use num_integer::Integer;
use std::collections::{BTreeMap, BTreeSet};

/// The indices with a constant value.
type Constants = BTreeMap<Var, Affine>;

/// `nodes` with the value of each constant index in place of the index. Only a coordinate keeps
/// its binding, because a call reads it.
pub(super) fn substituted(nodes: Vec<LoopNode>, constants: &Constants) -> Vec<LoopNode> {
    let mut out = Vec::with_capacity(nodes.len());
    for mut node in nodes {
        node.forms_mut(&mut |form: &mut Affine| *form = form.replace(&known(constants)));
        if let LoopNode::Let { index, value, body } = node {
            bind(index, value, body, constants, &mut out);
            continue;
        }
        if let Some(body) = node.body_mut() {
            *body = substituted(std::mem::take(body), constants);
        }
        out.push(node);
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
    fn forms_mut(&mut self, visit: &mut impl FnMut(&mut Affine)) {
        match self {
            Self::Let { value, .. } => visit(&mut value.numerator),
            Self::If { any, .. } | Self::Assume { any, .. } => {
                any.iter_mut().flatten().for_each(|test| visit(&mut test.form));
            }
            Self::Scan { ranges, .. } => {
                for LoopRange { guard, lower, upper, phase, .. } in ranges {
                    guard.iter_mut().map(|test| &mut test.form).for_each(&mut *visit);
                    lower.iter_mut().chain(upper).for_each(|bound| visit(&mut bound.numerator));
                    visit(phase);
                }
            }
            Self::Mark { indices, .. }
            | Self::Call { indices, .. }
            | Self::Launch { indices, .. } => {
                for (tests, values) in indices.iter_mut().flat_map(|index| &mut index.cases) {
                    tests.iter_mut().map(|test| &mut test.form).for_each(&mut *visit);
                    values.iter_mut().for_each(&mut *visit);
                }
            }
        }
    }

    /// The same for forms that stay.
    fn forms(&self, visit: &mut impl FnMut(&Affine)) {
        match self {
            Self::Let { value, .. } => visit(&value.numerator),
            Self::If { any, .. } | Self::Assume { any, .. } => {
                any.iter().flatten().for_each(|test| visit(&test.form));
            }
            Self::Scan { ranges, .. } => {
                for range in ranges {
                    range.guard.iter().for_each(|test| visit(&test.form));
                    range.lower.iter().chain(&range.upper).for_each(|b| visit(&b.numerator));
                    visit(&range.phase);
                }
            }
            Self::Mark { indices, .. }
            | Self::Call { indices, .. }
            | Self::Launch { indices, .. } => {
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

/// Whether a scan in `nodes` can have a bound, a guard or a loop too many.
fn is_loose(nodes: &[LoopNode]) -> bool {
    let varies = |bounds: &[Floor]| bounds.iter().any(|bound| bound.numerator.value().is_none());
    let loose = |range: &LoopRange| {
        let LoopRange { guard, lower, upper, .. } = range;
        let several = !guard.is_empty() || lower.len() > 1 || upper.len() > 1;
        several || varies(lower) && varies(upper)
    };
    LoopNode::walk(nodes)
        .any(|node| matches!(node, LoopNode::Scan { ranges, .. } if ranges.iter().any(loose)))
}

impl Context {
    /// Remove each bound and guard that the other bounds of its range and the enclosing nodes prove.
    pub(super) fn tighten(&self, nodes: &mut [LoopNode]) -> Result<()> {
        for node in nodes {
            if let LoopNode::Scan { index, ranges, .. } = node {
                for range in ranges {
                    self.drop_bounds(index.var(), range)?;
                }
                self.unrolled(node)?;
            }
            if is_loose(node.body()) {
                let inner = self.enter(node)?;
                node.body_mut().map_or(Ok(()), |body| inner.tighten(body))?;
            }
            // A guard makes the proofs inside shorter, so it goes last.
            if let LoopNode::Scan { index, ranges, .. } = node {
                for range in ranges {
                    self.drop_guards(index.var(), range)?;
                }
            }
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
