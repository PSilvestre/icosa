//! Depth-first integer search with one incumbent and one pivot counter.
use super::{AtomicUsize, Dictionary, Error, Int, LimitReason, Result, negate};
use num_integer::Integer;
use num_traits::{One, Signed, Zero};

/// The value of an objective and a point that attains it.
pub(super) type Solution = (Int, Vec<Int>);
/// The branches that can wait at once. Each holds a copy of the tableau.
const PENDING: usize = 256;

struct Node {
    lp: Dictionary,
    cost: Vec<Int>,
    fixed: Vec<(usize, Int)>,
}

impl Node {
    // Copy only the columns that can participate in an improving solution.
    fn root(lp: &Dictionary, cost: &[Int], cutoff: &Int) -> Result<Self> {
        let n = lp.free.len();
        let threshold = (cutoff + 1) * &lp.denominator - &cost[n];
        let columns: Vec<_> = (0..n).filter(|&i| cost[i] >= threshold).chain([n]).collect();
        let mut root = Self {
            lp: lp.try_copy(Some(&columns))?,
            cost: columns.iter().map(|&i| cost[i].clone()).collect(),
            fixed: vec![],
        };
        if columns.len() <= n {
            root.compact();
        }
        Ok(root)
    }

    // All nonbasic variables are nonnegative and integral. A single unit
    // costing more than the gap to the next improving value is impossible.
    // Only a private branch dictionary may discard these columns.
    fn tighten(&mut self, incumbent: &Int) -> bool {
        let n = self.lp.free.len();
        let threshold = (incumbent + 1) * &self.lp.denominator - &self.cost[n];
        if threshold > Int::zero() {
            return false;
        }
        if self.cost[..n].iter().any(|c| *c < threshold) {
            let keep: Vec<_> =
                self.cost[..n].iter().map(|c| *c >= threshold).chain([true]).collect();
            self.lp.retain_columns(&keep);
            let mut it = keep.iter();
            self.cost.retain(|_| *it.next().unwrap());
            self.compact();
        }
        true
    }

    // Discard constant nonnegative rows. An integral fixed coordinate
    // only shifts the branch bounds by an integer. Restore it at a leaf.
    fn compact(&mut self) {
        let lp = &mut self.lp;
        let n = lp.free.len();
        let mut i = 0;
        while i < lp.basic.len() {
            let row = &lp.rows[i];
            let rhs = &row[n];
            if rhs.is_negative()
                || !row[..n].iter().all(Zero::is_zero)
                || !rhs.is_multiple_of(&lp.denominators[i])
            {
                i += 1;
                continue;
            }
            let id = lp.basic.swap_remove(i);
            let denominator = lp.denominators.swap_remove(i);
            if id < 2 * lp.dim && !rhs.is_zero() {
                let value = rhs / denominator;
                self.fixed.push((id / 2, if id.is_multiple_of(2) { value } else { -value }));
            }
            lp.rows.swap_remove_row(i);
        }
    }

    // Branch on u - v before either part. Otherwise increasing both parts
    // can evade successive bounds without changing the signed coordinate.
    // The remaining coordinate v still has to be integral.
    fn fractional(&self, point: &[Int]) -> Option<(usize, Int)> {
        let d = &self.lp.denominator;
        let distance = |x: &Int| {
            let r = x.mod_floor(d);
            r.clone().min(d - r)
        };
        self.lp
            .pairs
            .clone()
            .step_by(2)
            .map(|i| (i, &point[i] - &point[i + 1]))
            .filter(|(_, x)| !x.is_multiple_of(d))
            .max_by_key(|(_, x)| distance(x))
            .or_else(|| {
                point
                    .iter()
                    .enumerate()
                    .filter(|(i, x)| !self.paired(*i) && !x.is_multiple_of(d))
                    .max_by_key(|(_, x)| distance(x))
                    .map(|(i, x)| (i, x.clone()))
            })
    }

    fn paired(&self, axis: usize) -> bool {
        let pairs = &self.lp.pairs;
        pairs.contains(&axis) && (axis - pairs.start).is_multiple_of(2)
    }

    // Keep the side of the nearest integer and return the other one. For
    // feasibility walk toward zero.
    fn split(&mut self, axis: usize, x: &Int) -> Result<Self> {
        let d = &self.lp.denominator;
        let up = if self.cost.iter().all(Zero::is_zero) {
            x.is_negative()
        } else {
            x.mod_floor(d) * 2 > *d
        };
        let mut coeff = vec![Int::zero(); self.lp.dim];
        coeff[axis] = if up { Int::one() } else { -Int::one() };
        if self.paired(axis) {
            coeff[axis + 1] = -&coeff[axis];
        }
        let rhs = if up { -x.div_ceil(d) } else { x.div_floor(d) };
        let bound = self.lp.expand(&coeff, rhs)?;
        let mut opposite = negate(&bound);
        *opposite.last_mut().unwrap() -= d;
        let mut other = Self {
            lp: self.lp.try_copy(None)?,
            cost: self.cost.clone(),
            fixed: self.fixed.clone(),
        };
        other.lp.append(opposite, d.clone())?;
        self.lp.append(bound, self.lp.denominator.clone())?;
        Ok(other)
    }
}

// First try to attain the rounded LP bound. Widen the objective interval
// after each proof of infeasibility. Every better point survives fixing,
// so a solution in any interval is globally optimal after its search ends.
pub(super) fn solve(
    lp: &Dictionary,
    cost: &[Int],
    budget: &AtomicUsize,
) -> Result<Option<Solution>> {
    let (rhs, reduced) = cost.split_last().unwrap();
    let upper = rhs.div_floor(&lp.denominator);
    let mut width = Int::one();
    loop {
        let cutoff = &upper - &width;
        let root = Node::root(lp, cost, &cutoff)?;
        if root.lp.free.len() == lp.free.len() {
            return search(root, budget, None);
        }
        if let Some(solution) = search(root, budget, Some(&cutoff))? {
            return Ok(Some(solution));
        }
        // Skip intervals that would fix the same columns, even for huge costs.
        let threshold = (&cutoff + 1) * &lp.denominator - rhs;
        let next = reduced.iter().filter(|c| **c < threshold).max().unwrap();
        width = (&width * 2_i32).max(&upper + 1 - (rhs + next).div_floor(&lp.denominator));
    }
}

// The best point above `cutoff`. Equal optima keep the earlier witness.
fn search(root: Node, budget: &AtomicUsize, cutoff: Option<&Int>) -> Result<Option<Solution>> {
    let mut best: Option<Solution> = None;
    let mut stack = vec![root];
    while let Some(mut node) = stack.pop() {
        crate::runtime::charge(crate::Work::IntegerNode, 1)?;
        let incumbent = best.as_ref().map(|s| &s.0).or(cutoff);
        if incumbent.is_some_and(|v| !node.tighten(v)) {
            continue;
        }
        // Appending a bound leaves the parent's reduced costs dual feasible.
        if !node.lp.repair(&mut node.cost, budget)? {
            continue;
        }
        let d = &node.lp.denominator;
        let value = node.cost[node.lp.free.len()].div_floor(d);
        if incumbent.is_some_and(|v| value <= *v) {
            continue;
        }
        let point = node.lp.numerators();
        if let Some((i, x)) = node.fractional(&point) {
            if stack.len() >= PENDING {
                return Err(Error::Limit(LimitReason::IntegerBranches));
            }
            stack.push(node.split(i, &x)?);
            stack.push(node);
        } else {
            let mut witness: Vec<_> = point.into_iter().map(|x| x / d).collect();
            for (i, v) in node.fixed {
                witness[i] += v;
            }
            best = Some((value, witness));
        }
    }
    Ok(best)
}
