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
    fn into_transpose(mut self) -> Self {
        if self.rows != self.cols {
            return self.transpose();
        }
        let n = self.rows;
        for i in 0..n {
            for j in i + 1..n {
                self.data.swap(i * n + j, j * n + i);
            }
        }
        self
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
        for (i, weights) in self.rows().enumerate() {
            rhs.accumulate(&mut m[i], weights);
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
        self.accumulate(&mut origin, weights);
        origin
    }

    fn accumulate(&self, output: &mut [Int], weights: &[Int]) {
        for (weight, row) in weights.iter().zip(self.rows()) {
            if weight.is_zero() {
                continue;
            }
            for (x, a) in output.iter_mut().zip(row) {
                x.add_product(weight, a);
            }
        }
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

    /// Call `update(i, row, pivot)` for each row `i` other than the pivot row `r`.
    pub(crate) fn eliminate(
        &mut self,
        r: usize,
        mut update: impl FnMut(usize, &mut [Int], &[Int]),
    ) {
        let cols = self.cols;
        let (before, rest) = self.data.split_at_mut(r * cols);
        let (pivot, after) = rest.split_at_mut(cols);
        for (i, row) in before.chunks_mut(cols).enumerate() {
            update(i, row, pivot);
        }
        for (i, row) in after.chunks_mut(cols).enumerate() {
            update(r + 1 + i, row, pivot);
        }
    }

    fn swap(&mut self, i: usize, j: usize) {
        for k in 0..self.cols {
            self.data.swap(i * self.cols + k, j * self.cols + k);
        }
    }
    /// Add `q` times row `j` to another row `i`. Returns the work: one step for each entry, and
    /// one for each further machine word that it writes.
    fn add(&mut self, i: usize, j: usize, q: &Int) -> usize {
        if q.is_zero() {
            return 0;
        }
        let range = |i: usize| i * self.cols..(i + 1) * self.cols;
        let rows = self.data.get_disjoint_mut([range(i), range(j)]);
        let [row, other] = rows.expect("two different rows");
        let mut words = 0;
        for (x, y) in row.iter_mut().zip(&*other).filter(|(_, y)| !y.is_zero()) {
            x.add_product(q, y);
            words += x.bits() / 64;
        }
        self.cols.saturating_add(usize::try_from(words).unwrap_or(usize::MAX))
    }
    /// Subtract `q` times row `j` from row `i` here and in `u`, and charge the work.
    fn subtract(
        &mut self,
        u: &mut Self,
        (i, j): (usize, usize),
        q: &Int,
        work: &mut Traversal,
    ) -> Result<()> {
        let q = -q;
        for m in [self, u] {
            work.add(m.add(i, j, &q))?;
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
                for x in &mut m[i] {
                    *x = -std::mem::take(x);
                }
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
                    let mut t = d.into_transpose();
                    t.clear(&mut vt, i, i, &mut work)?;
                    d = t.into_transpose();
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
        Ok((d, u, vt.into_transpose()))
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

    /// Row Hermite form H of the transpose Aᵀ without its zero rows, and unimodular U with
    /// U Aᵀ = H above zero rows. The rows of U after the first `H.rows` span ker A.
    pub(crate) fn transposed_hermite(&self) -> Result<(Self, Self)> {
        let (mut h, u) = self.transpose().hermite()?;
        h.retain_rows(|row| row.iter().any(|x| !x.is_zero()));
        Ok((h, u))
    }

    /// Columns span the full integer kernel, including non-primitive inputs.
    pub fn kernel(&self) -> Result<Self> {
        let solution = self.solution_lattice(&vec![Int::ZERO; self.rows])?;
        Ok(solution.expect("zero solves every homogeneous system").1)
    }

    /// Return a particular integral solution of A x = b when one exists.
    pub fn solve(&self, b: &[Int]) -> Result<Option<Vec<Int>>> {
        Ok(self.solution_lattice(b)?.map(|(origin, _)| origin))
    }

    // Each equation either fixes the next coordinate of Hᵀ z = b or checks a dependent row.
    // The columns of the second result span ker A.
    pub(crate) fn solution_lattice(&self, rhs: &[Int]) -> Result<Option<(Vec<Int>, Self)>> {
        if rhs.len() != self.rows {
            return Err(invalid("wrong right-hand side length"));
        }
        let (h, mut u) = self.transposed_hermite()?;
        let mut fixed = Vec::<Int>::with_capacity(h.rows);
        for (i, value) in rhs.iter().enumerate() {
            crate::runtime::check()?;
            let residual =
                value - fixed.iter().enumerate().map(|(pivot, x)| x * &h[pivot][i]).sum::<Int>();
            let pivot = fixed.len();
            if pivot < h.rows && !h[pivot][i].is_zero() {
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
        u.data.drain(..h.rows * self.cols);
        u.rows -= h.rows;
        Ok(Some((origin, u.into_transpose())))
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

    /// Reduce the rows, which are linearly independent, to a short basis of their lattice
    /// after Lenstra, Lenstra and Lovász.
    pub(crate) fn reduce_basis(&mut self) -> Result<()> {
        let mut mu = vec![vec![Q::zero(); self.rows]; self.rows];
        let mut k = 0;
        while k < self.rows {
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
