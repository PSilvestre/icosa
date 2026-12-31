//! The affine forms that nodes read, and the names in them.
use super::{LoopIndex, LoopNode, LoopRange};
use crate::algebra::Side;
use crate::{Affine, Name};
use std::collections::BTreeSet;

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

    /// Call `visit` with each form that the node itself reads.
    pub(super) fn forms_mut(&mut self, visit: &mut impl FnMut(&mut Affine)) {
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
