//! Exact primal and dual simplex. A dictionary row is the value of a
//! basic variable as an affine function of nonbasic variables, RHS last.
mod branch;
pub(crate) mod integer;
mod lex;
use crate::matrix::negate;
use crate::{Error, Int, LimitReason, Matrix, Rational as Q, Result, invalid, runtime::Workspace};
pub(crate) use lex::{Answer, coordinate_minimum, parametric_minimum};
use num_integer::Integer;
use num_traits::{One, Signed, ToPrimitive, Zero};
use std::sync::atomic::{AtomicUsize, Ordering};

const PIVOTS: usize = 100_000;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Optimum<T> {
    Empty,
    Unbounded,
    Finite { value: T, point: Vec<T> },
}

/// Incremental LP over unrestricted rational variables. Constraints are integral
/// rows [a..., b] meaning a.x + b >= 0. Objectives omit the constant.
/// Use [`Polyhedron::minimize_integer`](crate::Polyhedron::minimize_integer) for integer points.
#[derive(Debug)]
pub struct Simplex {
    dictionary: Dictionary,
    budget: AtomicUsize,
}

impl Clone for Simplex {
    fn clone(&self) -> Self {
        self.try_clone().expect("failed to allocate simplex copy")
    }
}

// The determinant of the basis is a common denominator of all rows. A pivot changes only the
// rows that contain the entering variable, so each row keeps the determinant of its last
// change as its own denominator. Rows over the determinant are integral too.
#[derive(Debug)]
struct Dictionary {
    dim: usize,
    pairs: std::ops::Range<usize>,
    next_slack: usize,
    /// The absolute determinant of the basis.
    denominator: Int,
    basic: Vec<usize>,
    free: Vec<usize>,
    /// The numerators of each basic variable, one column for each free variable, RHS last.
    rows: Matrix,
    /// The positive denominator of each row.
    denominators: Vec<Int>,
    workspace: Workspace,
}

/// The map from integers x and y to (x·mul + y·scale) / div. The division is exact, and `mul`
/// and `div` are positive.
struct Exchange<'a> {
    mul: &'a Int,
    scale: &'a Int,
    div: &'a Int,
    small: Option<((i64, i64), i64)>,
}

impl<'a> Exchange<'a> {
    fn new(mul: &'a Int, scale: &'a Int, div: &'a Int) -> Self {
        let small = mul.to_i64().zip(scale.to_i64()).zip(div.to_i64());
        Self { mul, scale, div, small }
    }

    #[inline]
    fn apply(&self, x: &Int, y: &Int) -> Int {
        if let Some(((mul, scale), div)) = self.small
            && let (Some(x), Some(y)) = (x.to_i64(), y.to_i64())
        {
            // Both products fit i128. Since mul is positive, the first
            // has magnitude strictly below 2^126 and the second at most 2^126.
            let sum = i128::from(x) * i128::from(mul) + i128::from(y) * i128::from(scale);
            debug_assert_eq!(sum % i128::from(div), 0);
            return match i64::try_from(sum) {
                Ok(sum) => Int::from(sum / div),
                Err(_) => Int::from(sum / i128::from(div)),
            };
        }
        self.wide(x, y)
    }

    fn wide(&self, x: &Int, y: &Int) -> Int {
        let mut sum = x * self.mul;
        if !y.is_zero() && !self.scale.is_zero() {
            sum += y * self.scale;
        }
        debug_assert!(sum.is_multiple_of(self.div));
        if self.div.is_one() { sum } else { sum / self.div }
    }

    /// Replace each x of `row` by its image with the entry y of `pivot`.
    fn update(&self, row: &mut [Int], pivot: &[Int]) {
        let (scales, moves) = (self.mul != self.div, !self.scale.is_zero());
        for (x, y) in row.iter_mut().zip(pivot) {
            if scales && !x.is_zero() || moves && !y.is_zero() {
                *x = self.apply(x, y);
            }
        }
    }
}

fn optimum<T>(result: Result<Option<(T, Vec<T>)>>) -> Result<Optimum<T>> {
    match result {
        Err(Error::Unbounded) => Ok(Optimum::Unbounded),
        Err(e) => Err(e),
        Ok(None) => Ok(Optimum::Empty),
        Ok(Some((value, point))) => Ok(Optimum::Finite { value, point }),
    }
}

impl Dictionary {
    // A projection lists the surviving free columns followed by the RHS.
    fn try_copy(&self, columns: Option<&[usize]>) -> Result<Self> {
        let mut workspace = self.workspace.fork();
        let rows = self.rows.try_copy(columns, &mut workspace)?;
        let free = match columns {
            Some(ids) => ids[..ids.len() - 1].iter().map(|&i| self.free[i]).collect(),
            None => self.free.clone(),
        };
        Ok(Self {
            dim: self.dim,
            pairs: self.pairs.clone(),
            next_slack: self.next_slack,
            denominator: self.denominator.clone(),
            basic: self.basic.clone(),
            free,
            rows,
            denominators: self.denominators.clone(),
            workspace,
        })
    }

    // The form over the determinant.
    fn expand(&self, coeff: &[Int], rhs: Int) -> Result<Vec<Int>> {
        if coeff.len() != self.dim {
            return Err(invalid("wrong coefficient count"));
        }
        let weight = |i: usize| {
            if i >= 2 * self.dim {
                return Int::zero();
            }
            let c = coeff[i / 2].clone();
            if i.is_multiple_of(2) { c } else { -c }
        };
        let mut row: Vec<_> =
            self.free.iter().copied().map(|i| weight(i) * &self.denominator).collect();
        row.push(rhs * &self.denominator);
        let zero = Int::ZERO;
        for ((&i, b), d) in self.basic.iter().zip(self.rows.rows()).zip(&self.denominators) {
            let weight = weight(i);
            if weight.is_zero() {
                continue;
            }
            let mul = weight.abs() * &self.denominator;
            let lift = Exchange::new(&mul, &zero, d);
            for (x, y) in row.iter_mut().zip(b).filter(|(_, y)| !y.is_zero()) {
                let y = lift.apply(y, &zero);
                if weight.is_negative() { *x -= y } else { *x += y }
            }
        }
        Ok(row)
    }
    fn append(&mut self, row: Vec<Int>, denominator: Int) -> Result<()> {
        self.rows.try_push_row(row, &mut self.workspace)?;
        self.denominators.push(denominator);
        self.basic.push(self.next_slack);
        self.next_slack += 1;
        Ok(())
    }
    fn constrain(&mut self, row: &[Int]) -> Result<()> {
        let (rhs, coeff) = row.split_last().ok_or_else(|| invalid("empty row"))?;
        self.append(self.expand(coeff, rhs.clone())?, self.denominator.clone())
    }
    fn equate(&mut self, row: &[Int]) -> Result<()> {
        self.constrain(row)?;
        self.constrain(&negate(row))
    }
    fn pivot(&mut self, r: usize, c: usize, cost: &mut [Int], budget: &AtomicUsize) -> Result<()> {
        crate::runtime::charge(crate::Work::Pivot, 1)?;
        budget
            .try_update(Ordering::Relaxed, Ordering::Relaxed, |n| n.checked_sub(1))
            .map_err(|_| Error::Limit(LimitReason::SimplexPivots))?;
        std::mem::swap(&mut self.basic[r], &mut self.free[c]);
        let pivot = &mut self.rows[r];
        let zero = Int::ZERO;
        if self.denominators[r] != self.denominator {
            let lift = Exchange::new(&self.denominator, &zero, &self.denominators[r]);
            for x in pivot.iter_mut().filter(|x| !x.is_zero()) {
                *x = lift.apply(x, &zero);
            }
        }
        // Bareiss updates use one exact division per entry.
        let next = pivot[c].abs();
        let positive = pivot[c].is_positive();
        pivot[c] = -&self.denominator;
        if positive {
            for v in pivot.iter_mut() {
                *v = -std::mem::take(v);
            }
        }
        let a = std::mem::take(&mut cost[c]);
        Exchange::new(&next, &a, &self.denominator).update(cost, pivot);
        self.denominators[r].clone_from(&next);
        let denominators = &mut self.denominators;
        self.rows.eliminate(r, |i, row, pivot| {
            if !row[c].is_zero() {
                let a = std::mem::take(&mut row[c]);
                Exchange::new(&next, &a, &denominators[i]).update(row, pivot);
                denominators[i].clone_from(&next);
            }
        });
        self.denominator = next;
        Ok(())
    }
    // Dual simplex restores feasibility after a cut. Bland's rule breaks ties.
    fn repair(&mut self, cost: &mut [Int], budget: &AtomicUsize) -> Result<bool> {
        let n = self.free.len();
        while let Some(i) = (0..self.basic.len())
            .filter(|&i| self.rows[i][n].is_negative())
            .min_by_key(|&i| self.basic[i])
        {
            let col = (0..n).filter(|&j| self.rows[i][j].is_positive()).min_by(|&a, &b| {
                let row = &self.rows[i];
                (&cost[b] * &row[a])
                    .cmp(&(&cost[a] * &row[b]))
                    .then(self.free[a].cmp(&self.free[b]))
            });
            let Some(j) = col else { return Ok(false) };
            self.pivot(i, j, cost, budget)?;
        }
        Ok(true)
    }
    fn optimize(&mut self, cost: &mut [Int], budget: &AtomicUsize) -> Result<bool> {
        let n = self.free.len();
        // Try the largest reduced cost first. Switch permanently to Bland's
        // rule after a bounded prefix so degeneracy cannot cause cycling.
        let mut fast = 2 * n;
        while let Some(j) = (0..n)
            .filter(|&j| cost[j].is_positive())
            .min_by_key(|&j| ((fast > 0).then_some(std::cmp::Reverse(&cost[j])), self.free[j]))
        {
            fast = fast.saturating_sub(1);
            let row = (0..self.basic.len()).filter(|&i| self.rows[i][j].is_negative()).min_by(
                |&a, &b| {
                    let (x, y) = (&self.rows[a], &self.rows[b]);
                    (&y[n] * &x[j]).cmp(&(&x[n] * &y[j])).then(self.basic[a].cmp(&self.basic[b]))
                },
            );
            let Some(i) = row else { return Ok(false) };
            self.pivot(i, j, cost, budget)?;
        }
        Ok(true)
    }
    // The basic solution when every row is integral.
    fn integral_point(&self) -> Option<Vec<Int>> {
        let (n, d) = (self.free.len(), &self.denominator);
        let mut rows = self.rows.rows().zip(&self.denominators);
        (d.is_one() || rows.all(|(r, d)| r[n].is_multiple_of(d)))
            .then(|| self.numerators().into_iter().map(|x| x / d).collect())
    }
    // The basic solution over the determinant.
    fn numerators(&self) -> Vec<Int> {
        let mut p = vec![Int::zero(); self.dim];
        for ((&i, row), d) in self.basic.iter().zip(self.rows.rows()).zip(&self.denominators) {
            if i < 2 * self.dim {
                let x = &row[self.free.len()] * &self.denominator / d;
                if i.is_multiple_of(2) {
                    p[i / 2] += x;
                } else {
                    p[i / 2] -= x;
                }
            }
        }
        p
    }

    // Before the first pivot, explicit signs can make one half of a
    // split variable redundant. Remove the sign row and keep it implicit
    // in the surviving nonnegative column. Axis IDs never change.
    fn signs(&mut self) {
        if self.free.len() != 2 * self.dim || !self.free.iter().copied().eq(0..self.free.len()) {
            return;
        }
        let n = self.free.len();
        let redundant = |r: &[Int]| {
            if !r[n].is_zero() {
                return None;
            }
            let mut nz = r.iter().enumerate().filter(|(_, x)| !x.is_zero());
            let (i, c) = nz.next()?;
            let sign = i % 2 == 0 && nz.next() == Some((i + 1, &-c)) && nz.next().is_none();
            sign.then(|| i + usize::from(c.is_positive()))
        };
        let columns: Vec<_> = self.rows.rows().map(redundant).collect();
        if columns.iter().any(Option::is_some) {
            let mut keep = vec![true; n + 1];
            for &i in columns.iter().flatten() {
                keep[i] = false;
            }
            self.rows.retain_rows(|r| redundant(r).is_none());
            let mut it = columns.iter();
            self.denominators.retain(|_| it.next().unwrap().is_none());
            self.basic = (2 * self.dim..2 * self.dim + self.denominators.len()).collect();
            self.retain_columns(&keep);
        }
    }

    fn retain_columns(&mut self, keep: &[bool]) {
        self.rows.retain_columns(keep);
        let mut it = keep.iter();
        self.free.retain(|_| *it.next().unwrap());
    }

    fn validate(&self, objective: &[Int]) -> Result<()> {
        if objective.len() != self.dim {
            return Err(invalid("wrong objective dimension"));
        }
        Ok(())
    }

    fn validate_all(&self, objectives: &[Vec<Int>]) -> Result<()> {
        objectives.iter().try_for_each(|obj| self.validate(obj))
    }

    fn cost(&mut self, objective: &[Int], budget: &AtomicUsize) -> Result<Option<Vec<Int>>> {
        self.validate(objective)?;
        self.signs();
        if !self.repair(&mut vec![Int::zero(); self.free.len() + 1], budget)? {
            return Ok(None);
        }
        let mut cost = self.expand(objective, Int::zero())?;
        if !self.optimize(&mut cost, budget)? {
            return Err(Error::Unbounded);
        }
        Ok(Some(cost))
    }

    // For x = (b + a·y)/d, the new slack is floor(b/d) + ceil(a/d)·y - x.
    // It is already integral on the lattice. Multiplying it by d would
    // needlessly inflate the determinant at every subsequent pivot.
    // Return the slack over d, and d.
    fn cut(&self) -> Option<(Vec<Int>, Int)> {
        if self.denominator.is_one() {
            return None;
        }
        let n = self.free.len();
        let i = (0..self.basic.len())
            .filter(|&i| !self.rows[i][n].is_multiple_of(&self.denominators[i]))
            .min_by_key(|&i| self.basic[i])?;
        let (row, d) = (&self.rows[i], &self.denominators[i]);
        let mut cut: Vec<_> = row.iter().map(|v| (-v).mod_floor(d)).collect();
        cut[n] = -row[n].mod_floor(d);
        Some((cut, d.clone()))
    }
}

impl Simplex {
    pub fn new(dim: usize) -> Self {
        Self::with_workspace(dim, dim, 0..0, Workspace::default())
            .expect("failed to allocate simplex")
    }
    /// Only the first `unrestricted` axes need a negative half.
    /// Adjacent axes in `pairs` encode signed differences for integer branching.
    pub(crate) fn with_workspace(
        dim: usize,
        unrestricted: usize,
        pairs: std::ops::Range<usize>,
        workspace: Workspace,
    ) -> Result<Self> {
        debug_assert!(unrestricted <= dim);
        debug_assert!(pairs.end <= dim && pairs.len().is_multiple_of(2));
        let next_slack = dim.checked_mul(2).ok_or(Error::ALLOCATION)?;
        let cols = dim
            .checked_add(unrestricted)
            .and_then(|n| n.checked_add(1))
            .ok_or(Error::ALLOCATION)?;
        let mut free = Vec::new();
        free.try_reserve_exact(cols - 1).map_err(|_| Error::ALLOCATION)?;
        free.extend((0..next_slack).filter(|&i| i.is_multiple_of(2) || i / 2 < unrestricted));
        Ok(Self {
            dictionary: Dictionary {
                dim,
                pairs,
                next_slack,
                denominator: Int::one(),
                basic: vec![],
                free,
                rows: Matrix::zeros(0, cols),
                denominators: vec![],
                workspace,
            },
            budget: AtomicUsize::new(PIVOTS),
        })
    }
    pub(crate) fn try_clone(&self) -> Result<Self> {
        Ok(Self {
            dictionary: self.dictionary.try_copy(None)?,
            budget: AtomicUsize::new(self.budget.load(Ordering::Relaxed)),
        })
    }
    /// Reset the pivot allowance shared by all subsequent queries.
    pub fn set_budget(&mut self, pivots: usize) {
        *self.budget.get_mut() = pivots;
    }
    pub fn constrain(&mut self, row: &[Int]) -> Result<()> {
        self.dictionary.constrain(row)
    }
    pub fn equate(&mut self, row: &[Int]) -> Result<()> {
        self.dictionary.equate(row)
    }
    pub fn maximize(&mut self, objective: &[Int]) -> Result<Optimum<Q>> {
        let lp = &mut self.dictionary;
        let cost = lp.cost(objective, &self.budget);
        let rational = |numerator| Q::new(numerator, lp.denominator.clone());
        let solution = |mut cost: Vec<Int>| {
            let point = lp.numerators().into_iter().map(rational).collect();
            (rational(cost.pop().unwrap()), point)
        };
        optimum(cost.map(|cost| cost.map(solution)))
    }

    /// Lexicographically minimize integer linear forms in place. Invalid
    /// dimensions leave the dictionary and budget untouched. Once solving
    /// starts, its cuts stay in the dictionary, and each completed objective restricts
    /// it to its optimum face, even if a later objective exhausts the budget.
    /// The search can run out of budget on an unbounded region.
    pub(crate) fn lex_min(&mut self, objectives: &[Vec<Int>]) -> Result<Option<Vec<Int>>> {
        self.dictionary.validate_all(objectives)?;
        lex_min(&mut self.dictionary, objectives, &self.budget)
    }
}

// The relaxed optimum after at most three Gomory cuts: the reduced costs and
// whether the relaxation is unbounded, or `None` when it is empty. An
// unbounded relaxation keeps zero costs.
fn relax(
    lp: &mut Dictionary,
    objective: &[Int],
    budget: &AtomicUsize,
) -> Result<Option<(Vec<Int>, bool)>> {
    let (mut cost, unbounded) = match lp.cost(objective, budget) {
        Err(Error::Unbounded) => (vec![Int::zero(); lp.free.len() + 1], true),
        other => {
            let Some(cost) = other? else { return Ok(None) };
            (cost, false)
        }
    };
    for _ in 0..3 {
        let Some((row, denominator)) = lp.cut() else { break };
        crate::runtime::charge(crate::Work::Cut, 1)?;
        lp.append(row, denominator)?;
        if !lp.repair(&mut cost, budget)? {
            return Ok(None);
        }
    }
    Ok(Some((cost, unbounded)))
}

// The largest integer value with a point that attains it, or `None` when there is no point.
// The search below the relaxed optimum spends from `branches`.
fn integer(
    lp: &mut Dictionary,
    objective: &[Int],
    budget: &AtomicUsize,
    branches: &AtomicUsize,
) -> Result<Option<branch::Solution>> {
    let Some((cost, unbounded)) = relax(lp, objective, budget)? else { return Ok(None) };
    let solution = match lp.integral_point() {
        Some(point) => Some((&cost[lp.free.len()] / &lp.denominator, point)),
        None => branch::solve(lp, &cost, branches)?,
    };
    if unbounded && solution.is_some() {
        return Err(Error::Unbounded);
    }
    Ok(solution)
}

fn lex_min(
    lp: &mut Dictionary,
    objectives: &[Vec<Int>],
    budget: &AtomicUsize,
) -> Result<Option<Vec<Int>>> {
    if objectives.is_empty() {
        return lex_min(lp, &[vec![Int::zero(); lp.dim]], budget);
    }
    let mut last = Vec::new();
    for obj in objectives {
        let mut row = negate(obj);
        let Some((value, point)) = integer(lp, &row, budget, budget)? else { return Ok(None) };
        row.push(-value);
        lp.equate(&row)?;
        last = point;
    }
    Ok(Some(last))
}
