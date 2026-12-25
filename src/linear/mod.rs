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

/// The fixed cap that can stop a rational solve.
pub(crate) const PIVOT_CAPS: &[LimitReason] = &[LimitReason::SimplexPivots];

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Optimum<T> {
    Empty,
    Unbounded,
    Finite { value: T, point: Vec<T> },
}

/// Incremental LP over unrestricted variables. Constraints are integral
/// rows [a..., b] meaning a.x + b >= 0. Objectives omit the constant.
/// Integer cuts and optimum faces stay in this dictionary, including
/// when a solve stops early. Use [`Simplex::into_workspace`] before mixing
/// rational, integer and lexicographic queries on the same model.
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

#[derive(Debug)]
struct Dictionary {
    dim: usize,
    pairs: std::ops::Range<usize>,
    next_slack: usize,
    denominator: Int,
    basic: Vec<usize>,
    free: Vec<usize>,
    // One row for each basic variable and one column for each free variable, RHS last.
    rows: Matrix,
    workspace: Workspace,
}

fn accumulate(row: &mut [Int], pivot: &[Int], scale: &Int) {
    if scale.is_zero() {
        return;
    }
    for (x, y) in row.iter_mut().zip(pivot) {
        if !y.is_zero() {
            *x += y * scale;
        }
    }
}

fn update(row: &mut [Int], pivot: &[Int], a: &Int, next: &Int, prior: &Int) {
    let unchanged = next == prior;
    if unchanged && a.is_zero() {
        return;
    }
    let small = (a.to_i64(), next.to_i64(), prior.to_i64());
    for (x, y) in row.iter_mut().zip(pivot) {
        if y.is_zero() && (x.is_zero() || unchanged) {
            continue;
        }
        if let (Some(scale), Some(mul), Some(div)) = small
            && let (Some(left), Some(right)) = (x.to_i64(), y.to_i64())
        {
            // Both products fit i128. Since mul is positive, the first
            // has magnitude strictly below 2^126 and the second at most 2^126.
            let sum = i128::from(left) * i128::from(mul) + i128::from(right) * i128::from(scale);
            debug_assert_eq!(sum % i128::from(div), 0);
            *x = Int::from(if div == 1 { sum } else { sum / i128::from(div) });
            continue;
        }
        update_wide(x, y, a, next, prior);
    }
}

fn update_wide(x: &mut Int, y: &Int, a: &Int, next: &Int, prior: &Int) {
    *x *= next;
    if !a.is_zero() && !y.is_zero() {
        *x += a * y;
    }
    if !prior.is_one() {
        debug_assert!(x.is_multiple_of(prior));
        *x /= prior;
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
            workspace,
        })
    }

    fn observe(&self) {
        if cfg!(feature = "allocation-metrics") && self.workspace.tracked() {
            let (rows, cols) = self.rows.shape();
            let nonzero = self.rows.rows().flatten().filter(|x| !x.is_zero()).count();
            eprintln!("tableau rows={rows} cols={cols} nonzero={nonzero}");
        }
    }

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
        for (&i, b) in self.basic.iter().zip(self.rows.rows()) {
            accumulate(&mut row, b, &weight(i));
        }
        Ok(row)
    }
    fn append(&mut self, row: Vec<Int>) -> Result<()> {
        self.rows.try_push_row(row, &mut self.workspace)?;
        self.basic.push(self.next_slack);
        self.next_slack += 1;
        Ok(())
    }
    fn constrain(&mut self, row: &[Int]) -> Result<()> {
        let (rhs, coeff) = row.split_last().ok_or_else(|| invalid("empty row"))?;
        self.append(self.expand(coeff, rhs.clone())?)
    }
    fn equate(&mut self, row: &[Int]) -> Result<()> {
        self.constrain(row)?;
        self.constrain(&negate(row))
    }
    fn pivot(&mut self, r: usize, c: usize, cost: &mut [Int], budget: &AtomicUsize) -> Result<()> {
        crate::runtime::charge(crate::Work::Pivot)?;
        budget
            .try_update(Ordering::Relaxed, Ordering::Relaxed, |n| n.checked_sub(1))
            .map_err(|_| Error::Limit(LimitReason::SimplexPivots))?;
        self.observe();
        std::mem::swap(&mut self.basic[r], &mut self.free[c]);
        let pivot = &mut self.rows[r];
        // A common positive denominator equals the absolute basis
        // determinant. Bareiss updates use one exact division per entry.
        let next = pivot[c].abs();
        let positive = pivot[c].is_positive();
        pivot[c] = -&self.denominator;
        if positive {
            for v in pivot.iter_mut() {
                *v = -std::mem::take(v);
            }
        }
        let prior = &self.denominator;
        let eliminate = |row: &mut [Int], pivot: &[Int]| {
            let a = std::mem::take(&mut row[c]);
            update(row, pivot, &a, &next, prior);
        };
        self.rows.eliminate(r, eliminate);
        eliminate(cost, &self.rows[r]);
        self.denominator = next;
        self.observe();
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
        (d.is_one() || self.rows.rows().all(|r| r[n].is_multiple_of(d)))
            .then(|| self.numerators().into_iter().map(|x| x / d).collect())
    }
    fn numerators(&self) -> Vec<Int> {
        let mut p = vec![Int::zero(); self.dim];
        for (&i, row) in self.basic.iter().zip(self.rows.rows()) {
            if i < 2 * self.dim {
                let x = &row[self.free.len()];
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
        let mut keep = vec![true; n + 1];
        self.rows.retain_rows(|r| {
            if !r[n].is_zero() {
                return true;
            }
            let mut nz = r.iter().enumerate().filter(|(_, x)| !x.is_zero());
            let Some((i, c)) = nz.next() else { return true };
            if i % 2 != 0 || nz.next() != Some((i + 1, &-c)) || nz.next().is_some() {
                return true;
            }
            keep[i + usize::from(c.is_positive())] = false;
            false
        });
        let rows = self.rows.shape().0;
        if self.basic.len() != rows {
            self.basic = (2 * self.dim..2 * self.dim + rows).collect();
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
    fn cut(&self) -> Option<Vec<Int>> {
        let d = &self.denominator;
        if d.is_one() {
            return None;
        }
        let n = self.free.len();
        let i = (0..self.basic.len())
            .filter(|&i| !self.rows[i][n].is_multiple_of(d))
            .min_by_key(|&i| self.basic[i])?;
        let row = &self.rows[i];
        let mut cut: Vec<_> = row.iter().map(|v| (-v).mod_floor(d)).collect();
        cut[n] = -row[n].mod_floor(d);
        Some(cut)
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
    /// Reset the allowance shared by all subsequent objectives, cuts and branches.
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

    /// Gomory cuts remain valid for subsequent integer queries. Use
    /// [`Self::into_workspace`] first to preserve the rational relaxation.
    pub fn maximize_integer(&mut self, objective: &[Int]) -> Result<Optimum<Int>> {
        optimum(integer(&mut self.dictionary, objective, &self.budget, &self.budget))
    }

    /// Lexicographically minimize integer linear forms in place. Invalid
    /// dimensions leave the dictionary and budget untouched. Once solving
    /// starts, each completed objective restricts the dictionary to its
    /// optimum face, even if a later objective exhausts the budget.
    pub fn lex_min(&mut self, objectives: &[Vec<Int>]) -> Result<Option<Vec<Int>>> {
        self.dictionary.validate_all(objectives)?;
        lex_min(&mut self.dictionary, objectives, &self.budget)
    }

    /// Reuse this basis and its remaining pivot allowance. The current
    /// constraints, including any cuts or faces already added in place,
    /// define the starting relaxation.
    pub fn into_workspace(self) -> SimplexWorkspace {
        SimplexWorkspace { rational: self, integer: None }
    }
}

/// Reusable bases for independent queries on the same linear constraints.
///
/// Start from a [`Polyhedron`](crate::Polyhedron) with
/// `model.simplex().into_workspace()`. Additional constraints apply to both
/// bases and leave the model untouched. The first integer maximization copies
/// the rational basis. Subsequent integer maximizations reuse its cuts.
/// Lexicographic queries use a private copy to preserve both warm bases
/// and keep optimum faces local to the query.
///
/// All queries spend the same pivot allowance. After interruption, valid
/// pivots and integer cuts may remain cached. The next solve restores
/// feasibility before optimizing, even if a cut was awaiting repair.
#[derive(Debug)]
pub struct SimplexWorkspace {
    /// The rational basis and the pivot allowance of all queries.
    rational: Simplex,
    integer: Option<Dictionary>,
}

impl SimplexWorkspace {
    /// Reset the remaining pivot allowance across all query types.
    pub fn set_budget(&mut self, pivots: usize) {
        self.rational.set_budget(pivots);
    }

    /// Add an inequality in the same row format as [`crate::Simplex::constrain`].
    pub fn constrain(&mut self, row: &[Int]) -> Result<()> {
        self.rational.constrain(row)?;
        if let Some(integer) = &mut self.integer {
            // Both dictionaries have the same original dimension.
            integer.constrain(row)?;
        }
        Ok(())
    }

    /// Add an equality in the same row format as [`crate::Simplex::equate`].
    pub fn equate(&mut self, row: &[Int]) -> Result<()> {
        self.constrain(row)?;
        self.constrain(&negate(row))
    }

    /// Maximize over the rational relaxation, ignoring integer cuts.
    pub fn maximize(&mut self, objective: &[Int]) -> Result<Optimum<Q>> {
        self.rational.maximize(objective)
    }

    /// Maximize over the lattice points, retaining valid cuts for reuse.
    pub fn maximize_integer(&mut self, objective: &[Int]) -> Result<Optimum<Int>> {
        let Simplex { dictionary, budget } = &self.rational;
        dictionary.validate(objective)?;
        let lp = match self.integer {
            Some(ref mut lp) => lp,
            None => self.integer.insert(dictionary.try_copy(None)?),
        };
        optimum(integer(lp, objective, budget, budget))
    }

    /// Return a lexicographically minimal integer point, or any integer
    /// witness for an empty list of objectives. Discard all optimum faces
    /// on both success and failure.
    pub fn lex_min(&mut self, objectives: &[Vec<Int>]) -> Result<Option<Vec<Int>>> {
        let Simplex { dictionary, budget } = &self.rational;
        let base = self.integer.as_ref().unwrap_or(dictionary);
        base.validate_all(objectives)?;
        // Only a subsequent objective needs the preceding optimum face.
        let cost = match objectives {
            [] => vec![Int::ZERO; base.dim],
            [objective] => negate(objective),
            _ => return lex_min(&mut base.try_copy(None)?, objectives, budget),
        };
        Ok(integer(&mut base.try_copy(None)?, &cost, budget, budget)?.map(|(_, point)| point))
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
        let Some(row) = lp.cut() else { break };
        crate::runtime::charge(crate::Work::Cut)?;
        lp.append(row)?;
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
