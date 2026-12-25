//! Parametric integer programming. The first columns of the input are
//! symbols. Keep them in the constant part of each ordered simplex row.
//! Region constraints use [symbols..., constant], including local floors.
use super::{Answer, Region, Row, Tableau, ordered};
use crate::linear::integer::IntegerProgram;
use crate::matrix::{negate, unit};
use crate::{Error, Int, LimitReason, Optimum, Result, Simplex};
use num_traits::{Signed, Zero};

#[derive(Clone)]
struct State {
    guard: Vec<Row>,
    tab: Tableau,
}

fn opposite(row: &[Int]) -> Row {
    let mut result = negate(row);
    *result.last_mut().unwrap() -= 1;
    result
}

impl State {
    fn new(rows: &[Row], symbols: usize, n: usize) -> Self {
        let (mut guard, mut main) = (vec![], vec![]);
        for row in rows {
            let (context, rest) = row.split_at(symbols);
            let (vars, constant) = rest.split_at(n);
            if vars.iter().all(Zero::is_zero) {
                guard.push([context, constant].concat());
            } else {
                main.push([vars, context, constant].concat());
            }
        }
        Self { guard, tab: Tableau::new(n, symbols + 1, main.iter().map(Vec::as_slice)) }
    }

    // An inconclusive sign check may safely split a region further.
    // A rational witness cannot certify an unbounded integer fiber.
    fn feasible(&self, extra: &[Int], exact: bool) -> Result<bool> {
        let n = extra.len() - 1;
        let rows = self.guard.iter().map(Vec::as_slice).chain([extra]);
        match ordered(n, rows.clone(), &mut 1024)? {
            Answer::Empty => Ok(false),
            Answer::Limit if exact => {
                let rows = rows.map(<[Int]>::to_vec).collect();
                Ok(IntegerProgram::new(n, rows)?.point()?.is_some())
            }
            Answer::Limit => {
                let mut lp = Simplex::new(n);
                for row in rows {
                    lp.constrain(row)?;
                }
                Ok(!matches!(lp.maximize(&vec![Int::zero(); n])?, Optimum::Empty))
            }
            _ => Ok(true),
        }
    }

    // Repair every uniformly violated row before splitting a mixed one.
    fn violation(&self) -> Result<Option<(usize, bool)>> {
        let n = self.tab.pos.len();
        if let Some(i) = self.tab.rows.rows().position(|r| r[r.len() - 2].is_negative()) {
            return Ok(Some((i, false)));
        }
        let mut split = None;
        for (i, r) in self.tab.rows.rows().enumerate() {
            let m = r.len() - 2;
            if r[m].is_positive() {
                continue;
            }
            let b = &r[n..m];
            if b[..b.len() - 1].iter().all(Zero::is_zero) {
                if b[b.len() - 1].is_negative() {
                    return Ok(Some((i, false)));
                }
                continue;
            }
            if self.guard.iter().any(|g| g == b) {
                continue;
            }
            if !self.feasible(&opposite(b), false)? {
                continue;
            }
            if !self.feasible(b, false)? {
                return Ok(Some((i, false)));
            }
            if split.is_none() || r[..n].iter().all(|a| !a.is_positive()) {
                split = Some((i, true));
            }
        }
        Ok(split)
    }

    // A symbolic remainder needs one floor in the context. Even when
    // it vanishes, pivoting on the new row is valid.
    fn cut(&mut self) -> Option<(usize, usize)> {
        let n = self.tab.pos.len();
        let (i, mut row) = self.tab.cut()?;
        let last = row.len() - 3;
        if row[n..last].iter().any(|a| !a.is_zero()) {
            for g in &mut self.guard {
                g.insert(g.len() - 1, Int::ZERO);
            }
            self.tab.rows.insert_column(last);
            let d = row[last + 2].clone();
            row.insert(last, d.clone());
            let remainder = negate(&row[n..last + 2]);
            let mut below = opposite(&remainder);
            *below.last_mut().unwrap() += &d;
            self.guard.extend([remainder, below]);
        }
        self.tab.rows.push_row(row);
        Some((self.tab.rows.shape().0 - 1, i))
    }

    /// The values of the first `outputs`, which have a least value. So each is a row with the
    /// coefficient one of `M`.
    fn answer(&self, outputs: usize) -> Vec<Row> {
        let n = self.tab.pos.len();
        let value = |&i: &usize| {
            let row = &self.tab.rows[i - n];
            let (m, d) = (row.len() - 2, &row[row.len() - 1]);
            debug_assert_eq!(&row[m], d);
            row[n..m].iter().map(|v| v / d).collect()
        };
        self.tab.pos[..outputs].iter().map(value).collect()
    }

    fn pivot(&mut self, i: usize) -> Result<bool> {
        let Some(j) = self.tab.entering(i) else { return Ok(false) };
        crate::runtime::charge(crate::Work::Pivot, 1)?;
        self.tab.pivot(i, j);
        Ok(true)
    }
}

/// The number of outputs before the first one that a ray of the decisions lowers. All fibers have
/// the same rays, so that output has no least value in any of them.
fn bounded(rows: &[Row], symbols: usize, n: usize, outputs: usize) -> Result<usize> {
    let mut rays = Simplex::new(n);
    for row in rows {
        rays.constrain(&[&row[symbols..symbols + n], &[Int::ZERO]].concat())?;
    }
    for i in 0..outputs {
        let lower = negate(&unit(n + 1, i));
        if matches!(rays.maximize(&lower[..n])?, Optimum::Unbounded) {
            return Ok(i);
        }
        rays.constrain(&lower)?;
    }
    Ok(outputs)
}

/// The minimum of the first `outputs` of `n` decisions in order, for all values of the symbols.
/// The regions cover each point with a completion and no other. Without outputs they are the
/// domain. A cap is an error, and never an incomplete list.
pub(crate) fn parametric_minimum(
    rows: &[Row],
    symbols: usize,
    n: usize,
    outputs: usize,
    keep_prefix: bool,
) -> Result<Vec<Region>> {
    // The caps of the region search and of its rational sign tests.
    const CAPS: &[LimitReason] =
        &[LimitReason::ParametricSimplex, LimitReason::ParametricCuts, LimitReason::SimplexPivots];
    let bounded = bounded(rows, symbols, n, outputs)?;
    if bounded < outputs && (!keep_prefix || bounded == 0) {
        return Ok(vec![Region { guard: rows.to_vec(), values: vec![] }]);
    }
    match solve(rows, symbols, n, bounded) {
        Err(error) if bounded > 0 && error.hit_cap(CAPS) => {
            super::moves::solve(rows, symbols, n, bounded)
        }
        regions => regions,
    }
}

fn solve(rows: &[Row], symbols: usize, n: usize, outputs: usize) -> Result<Vec<Region>> {
    let mut regions = vec![];
    let root = State::new(rows, symbols, n);
    if !root.feasible(&vec![Int::ZERO; symbols + 1], true)? {
        return Ok(regions);
    }
    let mut stack = vec![root];
    let mut budget = 4096usize;
    while let Some(mut state) = stack.pop() {
        loop {
            budget = budget.checked_sub(1).ok_or(Error::Limit(LimitReason::ParametricSimplex))?;
            if let Some((i, mixed)) = state.violation()? {
                if mixed {
                    let mut positive = state.clone();
                    let row = &state.tab.rows[i];
                    let b = &row[n..row.len() - 2];
                    positive.guard.push(b.to_vec());
                    stack.push(positive);
                    state.guard.push(opposite(b));
                }
                if !state.pivot(i)? {
                    break;
                }
            } else if let Some((i, k)) = state.cut() {
                crate::runtime::charge(crate::Work::Cut, 1)?;
                // Each symbolic cut widens every subsequent sign test.
                // Restart in slack space before nested floors dominate.
                let floors = state.tab.width() - (n + symbols + 3);
                if floors > 8 || i >= rows.len() + 32 {
                    return Err(Error::Limit(LimitReason::ParametricCuts));
                }
                if !state.pivot(i)? {
                    // No fractional decision coefficient. The cut is
                    // purely a restriction on the parameter domain.
                    let row = state.tab.rows.pop_row().unwrap();
                    let b = &row[n..row.len() - 2];
                    if !state.feasible(b, false)? {
                        break;
                    }
                    state.guard.push(b.to_vec());
                    for (v, c) in state.tab.rows[k][n..].iter_mut().zip(b) {
                        *v -= c;
                    }
                }
            } else {
                let values = state.answer(outputs);
                regions.push(Region { guard: state.guard, values });
                break;
            }
        }
    }
    Ok(regions)
}
