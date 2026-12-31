//! Shorter nodes with the same calls.
use super::{Context, LoopIndex, LoopNode, LoopRange, condition};
use crate::algebra::{Floor, Side};
use crate::name::Var;
use crate::solver::{Formula, known};
use crate::{Affine, Int, Name, Result};
use num_integer::Integer;
use num_traits::One;
use std::collections::{BTreeMap, BTreeSet};

/// `nodes` without bounds and guards that others prove, constant indices, and neighbours that
/// bind or test the same. `context` holds around them.
pub(super) fn shorter(mut nodes: Vec<LoopNode>, context: &Context) -> Result<Vec<LoopNode>> {
    context.tighten(&mut nodes)?;
    let mut nodes = substituted(nodes, &Constants::new());
    share(&mut nodes);
    Ok(nodes)
}

/// Merge neighbours that bind the same value or test the same conditions. The order of the calls
/// stays.
fn share(nodes: &mut Vec<LoopNode>) {
    for mut node in std::mem::take(nodes) {
        let absorbed = nodes.last_mut().is_some_and(|last| last.absorb(&mut node));
        if !absorbed {
            nodes.push(node);
        }
    }
    nodes.iter_mut().filter_map(LoopNode::body_mut).for_each(share);
}

/// The indices with a constant value.
type Constants = BTreeMap<Var, Affine>;

/// `nodes` with the value of each constant index in place of the index. Only a coordinate keeps
/// its binding, because a call reads it.
fn substituted(nodes: Vec<LoopNode>, constants: &Constants) -> Vec<LoopNode> {
    let mut out = Vec::with_capacity(nodes.len());
    for mut node in nodes {
        node.forms_mut(&mut |form: &mut Affine| *form = form.replace(&known(constants)));
        if let LoopNode::Let { index, value, body } = node {
            bind(index, value, body, constants, &mut out);
            continue;
        }
        if let LoopNode::Scan { ranges, .. } = &mut node {
            ranges.iter_mut().for_each(LoopRange::reduce);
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
        out.push(LoopNode::Let { index, value: constant.into(), body });
    } else {
        out.extend(body);
    }
}

impl LoopNode {
    /// Take over the body of the next node if both nodes bind or test the same.
    fn absorb(&mut self, next: &mut Self) -> bool {
        match (self, next) {
            (
                Self::Let { index, value, body },
                Self::Let { index: other, value: same, body: more },
            ) if index == other && value == same => body.append(more),
            (Self::If { any, body }, Self::If { any: same, body: more }) if any == same => {
                body.append(more);
            }
            _ => return false,
        }
        true
    }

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

impl Context {
    /// Remove each bound and guard that the other bounds of its range and the enclosing nodes prove.
    fn tighten(&self, nodes: &mut [LoopNode]) -> Result<()> {
        for node in nodes {
            if let LoopNode::Let { value, .. } = node
                && let Some(exact) = self.exact(value)?
            {
                *value = exact.into();
            }
            if let LoopNode::Scan { index, ranges, .. } = node {
                for range in ranges {
                    self.drop_bounds(index.var(), range)?;
                    self.evaluate(range)?;
                }
                self.without_loop(node)?;
            }
            if LoopNode::walk(node.body()).any(|node| matches!(node, LoopNode::Scan { .. })) {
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

    /// Replace each bound of `range` that has an affine form here.
    fn evaluate(&self, range: &mut LoopRange) -> Result<()> {
        for bound in &mut range.lower {
            let Floor { numerator, divisor } = bound.clone();
            if let Some(value) = self.exact(&Floor::ceiling(numerator, divisor))? {
                *bound = value.into();
            }
        }
        for bound in &mut range.upper {
            if let Some(value) = self.exact(bound)? {
                *bound = value.into();
            }
        }
        Ok(())
    }

    /// A scan that never runs twice without its loop: the only value and the tests that it is
    /// there.
    fn without_loop(&self, node: &mut LoopNode) -> Result<()> {
        let LoopNode::Scan { index, ranges, count: None, body, .. } = node else { return Ok(()) };
        let [range] = ranges.as_slice() else { return Ok(()) };
        let x = index.var();
        let LoopRange { lower, upper, phase, step, .. } = range;
        let is_single = |low: &Floor| upper.iter().any(|high| self.is_narrow(low, high, step));
        if !lower.iter().any(is_single) {
            return Ok(());
        }
        // The last value, or the first one if it has the only bound.
        let bound = match (lower.as_slice(), upper.as_slice()) {
            (_, [last]) => last.clone(),
            ([first], _) => {
                let last = step - Int::ONE;
                let Floor { numerator, divisor } = first;
                Floor::ceiling(
                    numerator.clone() + Affine::constant(last * divisor),
                    divisor.clone(),
                )
            }
            _ => return Ok(()),
        };
        let value = if step.is_one() {
            bound
        } else {
            // The greatest value of the progression that is not above the bound.
            let numerator = bound.numerator - phase.clone() * bound.divisor.clone();
            let steps = Floor { numerator, divisor: bound.divisor * step };
            let Some(steps) = self.exact(&steps)? else { return Ok(()) };
            (phase.clone() + steps * step.clone()).into()
        };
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
}
