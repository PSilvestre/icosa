//! Integer row operations with unimodular change of basis.
use crate::{
    Error, Int, Rational as Q, Result, invalid,
    runtime::{Traversal, Workspace},
};
use num_integer::Integer;
use num_traits::{Signed, Zero};
use std::ops::{Index, IndexMut};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Matrix {
    rows: usize,
    cols: usize,
    data: Vec<Int>,
}

impl Index<usize> for Matrix {
    type Output = [Int];
    fn index(&self, i: usize) -> &[Int] {
        &self.data[i * self.cols..(i + 1) * self.cols]
    }
}
impl IndexMut<usize> for Matrix {
    fn index_mut(&mut self, i: usize) -> &mut [Int] {
        &mut self.data[i * self.cols..(i + 1) * self.cols]
    }
}

impl Matrix {
    pub fn zeros(rows: usize, cols: usize) -> Self {
        Self { rows, cols, data: vec![Int::zero(); rows * cols] }
    }
    pub fn identity(n: usize) -> Self {
        let mut m = Self::zeros(n, n);
        for i in 0..n {
            m[i][i] = 1.into();
        }
        m
    }
    /// The matrix with these rows of `cols` entries.
    pub(crate) fn from_rows(cols: usize, rows: impl IntoIterator<Item: AsRef<[Int]>>) -> Self {
        let mut m = Self::zeros(0, cols);
        for row in rows {
            m.push_row(row.as_ref().iter().cloned());
        }
        m
    }
    pub fn shape(&self) -> (usize, usize) {
        (self.rows, self.cols)
    }
    #[must_use]
    pub fn transpose(&self) -> Self {
        let mut m = Self::zeros(self.cols, self.rows);
        for i in 0..self.rows {
            for j in 0..self.cols {
                m[j][i].clone_from(&self[i][j]);
            }
        }
        m
    }
    /// Maximum magnitude width of an entry (excluding its sign).
    pub fn max_bits(&self) -> u64 {
        self.data.iter().map(Int::bits).max().unwrap_or(0)
    }

    pub fn multiply(&self, rhs: &Self) -> Result<Self> {
        if self.cols != rhs.rows {
            return Err(invalid("incompatible matrix sizes"));
        }
        let mut m = Self::zeros(self.rows, rhs.cols);
        for i in 0..self.rows {
            for k in 0..self.cols {
                for (x, y) in m[i].iter_mut().zip(&rhs[k]) {
                    *x += &self[i][k] * y;
                }
            }
        }
        Ok(m)
    }
    pub(crate) fn rows(&self) -> impl ExactSizeIterator<Item = &[Int]> + Clone {
        (0..self.rows).map(|i| &self[i])
    }

    pub(crate) fn push_row(&mut self, row: impl IntoIterator<Item = Int>) {
        self.data.extend(row);
        self.rows += 1;
        assert_eq!(self.data.len(), self.rows * self.cols, "wrong row length");
    }

    fn reserve_cells(&mut self, cells: usize, workspace: &mut Workspace) -> Result<()> {
        workspace.resize(cells)?;
        self.data.try_reserve_exact(cells - self.data.len()).map_err(|_| Error::ALLOCATION)
    }

    pub(crate) fn try_push_row(&mut self, row: Vec<Int>, workspace: &mut Workspace) -> Result<()> {
        if workspace.tracked() && self.data.capacity() - self.data.len() < self.cols {
            let required = self.data.len().checked_add(self.cols).ok_or(Error::ALLOCATION)?;
            let capacity = self.data.capacity();
            self.reserve_cells(required.max(capacity + capacity / 2), workspace)?;
        }
        self.push_row(row);
        Ok(())
    }

    pub(crate) fn pop_row(&mut self) -> Option<Vec<Int>> {
        self.rows = self.rows.checked_sub(1)?;
        Some(self.data.split_off(self.rows * self.cols))
    }

    pub(crate) fn swap_remove_row(&mut self, i: usize) {
        self.swap(i, self.rows - 1);
        self.rows -= 1;
        self.data.truncate(self.rows * self.cols);
    }

    pub(crate) fn retain_rows(&mut self, mut keep: impl FnMut(&[Int]) -> bool) {
        let mut kept = 0;
        for i in 0..self.rows {
            if keep(&self[i]) {
                self.swap(kept, i);
                kept += 1;
            }
        }
        self.rows = kept;
        self.data.truncate(kept * self.cols);
    }

    pub(crate) fn try_copy(
        &self,
        columns: Option<&[usize]>,
        workspace: &mut Workspace,
    ) -> Result<Self> {
        let cols = columns.map_or(self.cols, <[usize]>::len);
        let mut out = Self::zeros(0, cols);
        let cells = self.rows.checked_mul(cols).ok_or(Error::ALLOCATION)?;
        out.reserve_cells(cells, workspace)?;
        if let Some(columns) = columns {
            for row in self.rows() {
                out.data.extend(columns.iter().map(|&j| row[j].clone()));
            }
        } else {
            out.data.extend_from_slice(&self.data);
        }
        out.rows = self.rows;
        Ok(out)
    }

    pub(crate) fn retain_columns(&mut self, keep: &[bool]) {
        let mut next = 0;
        for i in 0..self.data.len() {
            if keep[i % self.cols] {
                self.data.swap(next, i);
                next += 1;
            }
        }
        self.data.truncate(next);
        self.cols = keep.iter().filter(|&&k| k).count();
    }

    /// `origin + selfᵀ·weights`. A row without a weight has weight zero.
    pub(crate) fn combine(&self, mut origin: Vec<Int>, weights: &[Int]) -> Vec<Int> {
        for (weight, row) in weights.iter().zip(self.rows()) {
            for (x, a) in origin.iter_mut().zip(row) {
                *x += weight * a;
            }
        }
        origin
    }

    /// Insert a zero column before column `j`.
    pub(crate) fn insert_column(&mut self, j: usize) {
        let cols = self.cols + 1;
        let mut data = Vec::with_capacity(self.rows * cols);
        for i in 0..self.rows {
            data.extend_from_slice(&self[i][..j]);
            data.push(Int::ZERO);
            data.extend_from_slice(&self[i][j..]);
        }
        self.data = data;
        self.cols = cols;
    }

    /// Call `update(row, pivot)` for each row other than the pivot row `r`.
    /// The rows are independent, so a large matrix updates them in parallel.
    pub(crate) fn eliminate(&mut self, r: usize, update: impl Fn(&mut [Int], &[Int]) + Sync) {
        let cols = self.cols;
        if cols == 0 {
            return;
        }
        let (before, rest) = self.data.split_at_mut(r * cols);
        let (pivot, after) = rest.split_at_mut(cols);
        let pivot = &*pivot;
        #[cfg(feature = "parallel")]
        if self.rows >= 128 && self.rows * cols >= 32_768 && rayon::current_num_threads() > 1 {
            use rayon::prelude::*;
            before
                .par_chunks_mut(cols)
                .chain(after.par_chunks_mut(cols))
                .for_each(|row| update(row, pivot));
            return;
        }
        for row in before.chunks_mut(cols).chain(after.chunks_mut(cols)) {
            update(row, pivot);
        }
    }

    fn swap(&mut self, i: usize, j: usize) {
        for k in 0..self.cols {
            self.data.swap(i * self.cols + k, j * self.cols + k);
        }
    }
    fn add(&mut self, i: usize, j: usize, q: &Int) {
        if q.is_zero() {
            return;
        }
        for k in 0..self.cols {
            let d = &self[j][k] * q;
            self[i][k] += d;
        }
    }
    /// Machine words in row `i`. An update of the row costs at least this many steps.
    fn words(&self, i: usize) -> usize {
        self[i].iter().map(|x| 1 + usize::try_from(x.bits() / 64).unwrap_or(usize::MAX - 1)).sum()
    }
    /// Subtract `q` times row `j` from row `i` here and in `u`, and charge the words written.
    fn subtract(
        &mut self,
        u: &mut Self,
        (i, j): (usize, usize),
        q: &Int,
        work: &mut Traversal,
    ) -> Result<()> {
        let q = -q;
        for m in [self, u] {
            m.add(i, j, &q);
            work.add(m.words(i))?;
        }
        Ok(())
    }
    // Apply the Euclidean algorithm to a column, keeping the same
    // transformation on the identity so callers can recover solutions.
    fn clear(&mut self, u: &mut Self, i: usize, j: usize, work: &mut Traversal) -> Result<()> {
        for k in i + 1..self.rows {
            while !self[k][j].is_zero() {
                if !self[i][j].is_zero() && self[k][j].is_multiple_of(&self[i][j]) {
                    let q = &self[k][j] / &self[i][j];
                    self.subtract(u, (k, i), &q, work)?;
                    break;
                }
                let q = &self[i][j] / &self[k][j];
                self.subtract(u, (i, k), &q, work)?;
                self.swap(i, k);
                u.swap(i, k);
            }
        }
        if self[i][j].is_negative() {
            for m in [self, u] {
                m.add(i, i, &(-2).into());
            }
        }
        Ok(())
    }
    /// Row Hermite form H and unimodular U with H = U A.
    pub fn hermite(&self) -> Result<(Self, Self)> {
        let (mut h, mut u) = (self.clone(), Self::identity(self.rows));
        let mut work = Traversal::default();
        let mut i = 0;
        for j in 0..self.cols {
            if i == self.rows {
                break;
            }
            h.clear(&mut u, i, j, &mut work)?;
            if h[i][j].is_zero() {
                continue;
            }
            for k in 0..i {
                let q = h[k][j].div_floor(&h[i][j]);
                h.subtract(&mut u, (k, i), &q, &mut work)?;
            }
            i += 1;
        }
        Ok((h, u))
    }
    /// Smith form D with D = U A V. Returns (D, U, V).
    pub fn smith(&self) -> Result<(Self, Self, Self)> {
        let mut work = Traversal::default();
        let (mut d, mut u, mut vt) =
            (self.clone(), Self::identity(self.rows), Self::identity(self.cols));
        for i in 0..self.rows.min(self.cols) {
            let Some(k) = (i..self.rows).find(|&k| d[k][i..].iter().any(|x| !x.is_zero())) else {
                break;
            };
            d.swap(i, k);
            u.swap(i, k);
            loop {
                d.clear(&mut u, i, i, &mut work)?;
                if d[i][i + 1..].iter().any(|x| !x.is_zero()) {
                    let mut t = d.transpose();
                    t.clear(&mut vt, i, i, &mut work)?;
                    d = t.transpose();
                    continue;
                }
                // A non-divisible entry forces a strictly smaller pivot.
                let bad = (i + 1..self.rows)
                    .find(|&k| d[k][i + 1..].iter().any(|x| !x.is_multiple_of(&d[i][i])));
                let Some(k) = bad else { break };
                d.add(i, k, &1.into());
                u.add(i, k, &1.into());
            }
        }
        Ok((d, u, vt.transpose()))
    }

    // H = U A is triangular. Solve H B = det(H) U over the integers,
    // then remove the common content to get the least scale for A⁻¹.
    pub(crate) fn scaled_inverse(&self) -> Result<Option<(Self, Int)>> {
        if self.rows != self.cols {
            return Err(invalid("expected a square matrix"));
        }
        let (h, mut inverse) = self.hermite()?;
        let n = self.rows;
        let mut den: Int = (0..n).map(|i| &h[i][i]).product();
        if den.is_zero() {
            return Ok(None);
        }
        for i in (0..n).rev() {
            crate::runtime::check()?;
            for x in &mut inverse[i] {
                *x *= &den;
            }
            for (j, entry) in h[i].iter().enumerate().skip(i + 1) {
                inverse.add(i, j, &-entry);
            }
            for x in &mut inverse[i] {
                debug_assert!(x.is_multiple_of(&h[i][i]));
                *x /= &h[i][i];
            }
        }
        let g = inverse.data.iter().fold(den.clone(), |g, x| g.gcd(x));
        if g > Int::from(1) {
            den /= &g;
            for x in &mut inverse.data {
                *x /= &g;
            }
        }
        Ok(Some((inverse, den)))
    }

    /// Columns span the full integer kernel, including non-primitive inputs.
    pub fn kernel(&self) -> Result<Self> {
        let (h, mut u) = self.transpose().hermite()?;
        let rank = (0..h.rows).take_while(|&i| h[i].iter().any(|x| !x.is_zero())).count();
        let free = u.data.split_off(rank * h.rows);
        Ok(Self { rows: h.rows - rank, cols: h.rows, data: free }.transpose())
    }

    /// Return a particular integral solution of A x = b when one exists.
    pub fn solve(&self, b: &[Int]) -> Result<Option<Vec<Int>>> {
        Ok(self.solution_lattice(b)?.map(|(origin, _)| origin))
    }

    // H = U Aᵀ. Each equation either fixes the next coordinate of
    // Hᵀ z = b or checks a dependent row. The free rows of U span ker A.
    pub(crate) fn solution_lattice(&self, rhs: &[Int]) -> Result<Option<(Vec<Int>, Self)>> {
        if rhs.len() != self.rows {
            return Err(invalid("wrong right-hand side length"));
        }
        let (h, mut u) = self.transpose().hermite()?;
        let mut fixed = Vec::<Int>::with_capacity(self.cols);
        for (i, value) in rhs.iter().enumerate() {
            crate::runtime::check()?;
            let residual =
                value - fixed.iter().enumerate().map(|(pivot, x)| x * &h[pivot][i]).sum::<Int>();
            let pivot = fixed.len();
            if pivot < self.cols && !h[pivot][i].is_zero() {
                let (quotient, remainder) = residual.div_rem(&h[pivot][i]);
                if !remainder.is_zero() {
                    return Ok(None);
                }
                fixed.push(quotient);
            } else if !residual.is_zero() {
                return Ok(None);
            }
        }
        let origin = u.combine(vec![Int::ZERO; self.cols], &fixed);
        u.data.drain(..fixed.len() * self.cols);
        u.rows -= fixed.len();
        Ok(Some((origin, u.transpose())))
    }
}

impl<const R: usize, const C: usize> From<[[i64; C]; R]> for Matrix {
    fn from(a: [[i64; C]; R]) -> Self {
        Self { rows: R, cols: C, data: a.into_iter().flatten().map(Int::from).collect() }
    }
}

pub(crate) fn dot(a: &[Int], b: &[Int]) -> Int {
    a.iter().zip(b).filter(|(x, y)| !x.is_zero() && !y.is_zero()).map(|(x, y)| x * y).sum()
}

pub(crate) fn negate(v: &[Int]) -> Vec<Int> {
    v.iter().map(std::ops::Neg::neg).collect()
}

/// The unit vector of axis `i` in `n` coordinates.
pub(crate) fn unit(n: usize, i: usize) -> Vec<Int> {
    let mut v = vec![Int::ZERO; n];
    v[i] = Int::ONE;
    v
}

// Candidate bases in lexicographic order, including the unique empty basis.
pub(crate) fn bases(rows: usize, n: usize) -> impl Iterator<Item = Vec<usize>> {
    std::iter::successors((rows >= n).then(|| (0..n).collect::<Vec<_>>()), move |basis| {
        let i = (0..n).rev().find(|&i| basis[i] < rows - n + i)?;
        let start = basis[i] + 1;
        Some(basis[..i].iter().copied().chain(start..start + (n - i)).collect())
    })
}

impl Matrix {
    // Off-diagonal entries are Gram-Schmidt coefficients. The diagonal
    // stores squared lengths, so all comparisons stay rational.
    fn gram(&self, k: usize, mu: &mut [Vec<Q>]) -> Result<()> {
        for j in 0..=k {
            crate::runtime::check()?;
            let product = dot(&self[k], &self[j]);
            let mut v = Q::from_integer(product);
            for i in 0..j {
                v -= &mu[k][i] * &mu[j][i] * &mu[i][i];
            }
            mu[k][j] = if k == j { v } else { v / &mu[j][j] };
        }
        Ok(())
    }

    pub(crate) fn reduce_basis(&mut self) -> Result<()> {
        let mut mu = vec![vec![Q::zero(); self.rows]; self.rows];
        let mut k = 0;
        while k < self.rows {
            #[cfg(icosa_diagnostics)]
            crate::projection_reference::reduction_step();
            self.gram(k, &mut mu)?;
            for j in (0..k).rev() {
                crate::runtime::check()?;
                let q = mu[k][j].round().to_integer();
                if !q.is_zero() {
                    self.add(k, j, &-&q);
                    for i in 0..j {
                        let change = &mu[j][i] * &q;
                        mu[k][i] -= change;
                    }
                    mu[k][j] -= q;
                }
            }
            if k > 0
                && mu[k][k]
                    < &mu[k - 1][k - 1]
                        * (Q::new(3.into(), 4.into()) - &mu[k][k - 1] * &mu[k][k - 1])
            {
                self.swap(k - 1, k);
                k -= 1;
            } else {
                k += 1;
            }
        }
        Ok(())
    }
}
