//! Proofs about finished loops.
use super::simplify::Context;
use super::{LoopNode, LoopRange, atom};
use crate::name::Var;
use crate::solver::Formula;
use crate::{Affine, Int, Result, invalid};
use num_traits::ToPrimitive;

/// The loop in the pseudocode, without its body.
fn head(node: &LoopNode) -> String {
    let text = node.to_string();
    text.lines().next().unwrap_or_default().trim_end_matches(':').to_owned()
}

/// Set the count of each outermost loop of `nodes`, or name two runs with different counts.
pub(super) fn fixed(nodes: &mut [LoopNode], context: &Context) -> Result<()> {
    for node in nodes {
        let name = head(node);
        let failed = |what: String| invalid(format!("`{name}` has no fixed count: {what}"));
        match node {
            LoopNode::Let { index, value, body } => {
                fixed(body, &context.bound(index.var(), value)?)?;
            }
            LoopNode::If { .. } => return Err(failed("it can be empty".into())),
            LoopNode::Scan { index, ranges, count, .. } => {
                let [range] = ranges.as_slice() else {
                    return Err(failed("it runs over a union".into()));
                };
                let x = index.var();
                // The values with `more` later ones, over the enclosing indices.
                let least = |more: &Int| -> Result<Formula> {
                    let first = Affine::variable(x);
                    let last = first.clone() + Affine::constant(&range.step * more);
                    range.tests(&first).and(&range.tests(&last))?.project([x])
                };
                let Some((n, run)) = context.iterations(x, range)? else {
                    return Err(failed("a run is too long".into()));
                };
                let at = |example: String| failed(format!("{n} at {run}, but not at {example}"));
                if let Some(example) = context.example(&least(&n)?)? {
                    return Err(at(example));
                }
                if n > Int::ZERO
                    && let Some(example) = context.counterexample(&least(&(&n - 1))?)?
                {
                    return Err(at(example));
                }
                *count = n.to_u64();
            }
            LoopNode::Mark { body, .. } | LoopNode::Assume { body, .. } => fixed(body, context)?,
            LoopNode::Call { .. } | LoopNode::Launch { .. } => {}
        }
    }
    Ok(())
}

/// The union of the tests of `ranges` on `x`.
fn union(ranges: &[LoopRange], x: &Affine) -> Formula {
    let mut all = Formula::default();
    for range in ranges {
        all.append(range.tests(x));
    }
    all
}

/// Check that nothing inside the loops depends on a test. A test that always holds goes.
/// `inside` says that `nodes` are in the loop already.
pub(super) fn plain(nodes: &mut Vec<LoopNode>, context: &Context, inside: bool) -> Result<()> {
    for mut node in std::mem::take(nodes) {
        let name = head(&node);
        let failed = |what: &str, example: String| {
            Err(invalid(format!("the loop is not plain: `{name}` {what} at {example}")))
        };
        match &mut node {
            LoopNode::Let { index, value, body } => {
                plain(body, &context.bound(index.var(), value)?, inside)?;
            }
            LoopNode::If { any, body } => {
                let mut tests = Formula::default();
                for all in &*any {
                    tests.append(Formula::all(all.iter().map(atom)));
                }
                let example = if inside { context.counterexample(&tests)? } else { None };
                if let Some(example) = example {
                    return failed("does not hold", example);
                }
                plain(body, &context.given_also(&tests)?, inside)?;
                if inside {
                    nodes.append(body);
                    continue;
                }
            }
            LoopNode::Scan { index, ranges, body, .. } => {
                let x = index.var();
                if inside {
                    for range in &mut *ranges {
                        context.loosen(x, range)?;
                        let guard = Formula::all(range.guard.iter().map(atom));
                        if let Some(example) = context.counterexample(&guard)? {
                            return failed("has a range that does not run", example);
                        }
                        range.guard.clear();
                    }
                    *ranges = context.distinct(x, std::mem::take(ranges))?;
                    if ranges.len() > 1 {
                        let own = union(ranges, &Affine::variable(x));
                        let example = context.example(&own)?.unwrap_or_default();
                        return failed("runs over a union", example);
                    }
                    if let Some(example) = context.optional(x, ranges)? {
                        return failed("runs at most once and is empty", example);
                    }
                }
                plain(body, &context.within(x, ranges, None)?, true)?;
            }
            LoopNode::Mark { body, .. } | LoopNode::Assume { body, .. } => {
                plain(body, context, inside)?;
            }
            LoopNode::Call { .. } | LoopNode::Launch { .. } => {}
        }
        nodes.push(node);
    }
    Ok(())
}

impl Context {
    /// Enclosing values where a scan that never runs twice is empty.
    fn optional(&self, x: Var, ranges: &[LoopRange]) -> Result<Option<String>> {
        let [range] = ranges else { return Ok(None) };
        let first = Affine::variable(x);
        let next = first.clone() + Affine::constant(range.step.clone());
        let twice = range.tests(&first).and(&range.tests(&next))?;
        if self.allows(&twice)? {
            return Ok(None);
        }
        self.counterexample(&range.tests(&first).project([x])?)
    }
}
