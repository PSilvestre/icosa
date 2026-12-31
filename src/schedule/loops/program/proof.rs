//! Proofs about finished loops.
use super::context::{Context, example};
use super::parts::present;
use super::request::Site;
use super::{LoopIndex, LoopNode, LoopRange, all, either, text, union};
use crate::name::Var;
use crate::schedule::loops::shape::Need;
use crate::solver::Formula;
use crate::{Affine, Error, Int, Result, invalid};
use num_integer::Integer;
use num_traits::ToPrimitive;

/// How the nodes of a request contain its loop.
pub(super) enum Extent<'a> {
    /// They hold the loop over this index.
    Loop(Var),
    /// They are the body for the only value of the index.
    Single,
    /// They are the copies for the values of the index in these ranges.
    Copies(Var, &'a [LoopRange]),
}

impl Need {
    /// Prove the need for the loops of `site`, or fail with an example.
    pub(super) fn prove(
        self,
        nodes: &mut Vec<LoopNode>,
        site: &Site,
        extent: &Extent,
    ) -> Result<()> {
        match (self, extent) {
            (Self::Fixed, Extent::Loop(x)) => prove_fixed(nodes, *x, site.context),
            (Self::Fixed, Extent::Single) => exists(site),
            (Self::Fixed, Extent::Copies(x, ranges)) => count(*x, ranges, site.context).map(drop),
            (Self::Plain, Extent::Loop(x)) => prove_plain(nodes, site.context, Some(*x)),
            (Self::Plain, Extent::Single | Extent::Copies(..)) => {
                prove_plain(nodes, site.context, None)
            }
        }
    }
}

fn varies(head: &str, what: &str) -> Error {
    invalid(format!("`{head}` has no fixed count: {what}"))
}

/// Set the count of each loop over `x`.
fn prove_fixed(nodes: &mut [LoopNode], x: Var, context: &Context) -> Result<()> {
    for node in nodes {
        match node {
            LoopNode::Let { index, .. } if index.var() == x => {}
            LoopNode::Scan { index, ranges, count: found, .. } if index.var() == x => {
                *found = count(x, ranges, context)?;
            }
            _ => {
                if let LoopNode::If { any, .. } = node
                    && let Some(example) = context.counterexample(&either(any))?
                {
                    return Err(varies(&node.head(), &format!("it is empty at {example}")));
                }
                let context = context.enter(node)?;
                node.body_mut().map_or(Ok(()), |body| prove_fixed(body, x, &context))?;
            }
        }
    }
    Ok(())
}

/// The iterations of every run of a loop over `x`, or two runs with different numbers.
fn count(x: Var, ranges: &[LoopRange], context: &Context) -> Result<Option<u64>> {
    let failed = |what: &str| {
        let mut ranges = ranges.to_vec();
        for range in &mut ranges {
            if let Err(error) = context.drop_bounds(x, range) {
                return error;
            }
        }
        varies(&text::scan(LoopIndex::of(x), &ranges), what)
    };
    let [range] = ranges else { return Err(failed("it runs over a union")) };
    // The values with `more` later ones, over the enclosing indices.
    let least = |more: &Int| -> Result<Formula> {
        let first = Affine::variable(x);
        let last = first.clone() + Affine::constant(&range.step * more);
        range.tests(&first).and(&range.tests(&last))?.project([x])
    };
    let Some((n, run)) = context.iterations(x, range)? else {
        return Err(failed("a run is too long"));
    };
    let at = |example: String| failed(&format!("{n} at {run}, but not at {example}"));
    if let Some(example) = context.example(&least(&n)?)? {
        return Err(at(example));
    }
    if n > Int::ZERO
        && let Some(example) = context.counterexample(&least(&(&n - 1))?)?
    {
        return Err(at(example));
    }
    Ok(n.to_u64())
}

/// Check that the only value of a level occurs in every run.
fn exists(site: &Site) -> Result<()> {
    let present = present(site.parts, &site.tests, site.x)?;
    site.context.counterexample(&present)?.map_or(Ok(()), |example| {
        Err(varies(&format!("level {}", site.level), &format!("it is empty at {example}")))
    })
}

/// Check that nothing inside the loops over `outside` depends on a test. A test that always holds
/// goes. Without an index, `nodes` are inside the loop.
fn prove_plain(nodes: &mut Vec<LoopNode>, context: &Context, outside: Option<Var>) -> Result<()> {
    for mut node in std::mem::take(nodes) {
        let failed = |head: String, what: &str, example: String| {
            Err(invalid(format!("the loop is not plain: `{head}` {what} at {example}")))
        };
        let mut below = outside;
        if let LoopNode::Let { index, .. } | LoopNode::Scan { index, .. } = &node {
            below = below.filter(|&x| x != index.var());
        }
        if outside.is_none() {
            if let LoopNode::If { any, body } = &mut node {
                if let Some(example) = context.counterexample(&either(any))? {
                    return failed(node.head(), "does not hold", example);
                }
                prove_plain(body, context, below)?;
                nodes.append(body);
                continue;
            }
            if let LoopNode::Scan { index, ranges, .. } = &mut node {
                let x = index.var();
                for range in &mut *ranges {
                    context.drop_guards(x, range)?;
                    if let Some(example) = context.counterexample(&all(&range.guard))? {
                        return failed(node.head(), "has a range that does not run", example);
                    }
                    range.guard.clear();
                }
                *ranges = context.distinct(x, std::mem::take(ranges))?;
                if ranges.len() > 1 {
                    let example = context.example(&union(ranges, x))?.unwrap_or_default();
                    return failed(node.head(), "runs over a union", example);
                }
                if let Some(example) = context.optional(x, ranges)? {
                    return failed(node.head(), "runs at most once and is empty", example);
                }
            }
        }
        let inner = context.enter(&node)?;
        node.body_mut().map_or(Ok(()), |body| prove_plain(body, &inner, below))?;
        nodes.push(node);
    }
    Ok(())
}

impl Context {
    /// Enclosing values where a scan that never runs twice is empty.
    fn optional(&self, x: Var, ranges: &[LoopRange]) -> Result<Option<String>> {
        let [range] = ranges else { return Ok(None) };
        if self.repeats(x, range)? {
            return Ok(None);
        }
        self.counterexample(&range.tests(&Affine::variable(x)).project([x])?)
    }

    /// The iterations of `range` in some run of the loop, and the values around it.
    fn iterations(&self, x: Var, range: &LoopRange) -> Result<Option<(Int, String)>> {
        let mut point = self.sample()?;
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
}
