//! Feautrier's ordered simplex for a single conjunction. Every column in
//! the map back to the original coordinates is lexicographically positive.
//! Hence setting all nonbasic variables to zero minimizes the entire tuple
//! as soon as the resulting sample is feasible.
mod moves;
mod parametric;
use crate::{Int, Matrix, Result};
use num_integer::Integer;
use num_traits::{One, Signed, Zero};
pub(crate) use parametric::parametric_minimum;

type Row = Vec<Int>;

/// A part of the symbols with one affine optimum. A row is `[symbols..., floors..., constant]`,
/// where a floor is a column that `guard` defines. Each integer point of the guard has an integer
/// completion, but the guard can have no integer point.
pub(crate) struct Region {
    pub(crate) guard: Vec<Row>,
    /// The minimum of each output before the first one that has no least value.
    pub(crate) values: Vec<Row>,
}

// A row [a..., b, m, d] has value (a·y + b + m M) / d for y >= 0.
// M is formally larger than every constant and divisible by every d.
// Shifting each unrestricted coordinate to x + M starts with the identity.
#[derive(Clone)]
struct Tableau {
    rows: Matrix,
    // Coordinate i is in column pos[i] or, if >= n, in row pos[i] - n.
    pos: Vec<usize>,
}

pub(crate) enum Answer {
    Point(Vec<Int>),
    Empty,
    Unbounded,
    Limit,
}

fn normalize(row: &mut [Int]) {
    let mut g = row.last().unwrap().clone();
    for x in &*row {
        if g.is_one() {
            return;
        }
        g = g.gcd(x);
    }
    for x in row {
        *x /= &g;
    }
}

impl Tableau {
    // The constant part b can have several columns.
    fn new<'a>(n: usize, constants: usize, input: impl Iterator<Item = &'a [Int]>) -> Self {
        let mut rows = Matrix::zeros(0, n + constants + 2);
        for a in input {
            let m = -a[..n].iter().sum::<Int>();
            rows.push_row(a.iter().cloned().chain([m, Int::one()]));
        }
        Self { rows, pos: (0..n).collect() }
    }

    fn width(&self) -> usize {
        self.rows.shape().1
    }

    // Pick the least normalized change to the original coordinates. Row
    // denominators cancel because both columns are in the same row.
    fn less(&self, pivot: usize, a: usize, b: usize) -> bool {
        let n = self.pos.len();
        let pivot_row = &self.rows[pivot];
        for &i in &self.pos {
            if i == a || i == b {
                return i == b;
            }
            if i >= n {
                let x = &self.rows[i - n];
                let (left, right) = (&x[a] * &pivot_row[b], &x[b] * &pivot_row[a]);
                if left != right {
                    return left < right;
                }
            }
        }
        false
    }

    fn entering(&self, r: usize) -> Option<usize> {
        let row = &self.rows[r];
        (0..self.pos.len())
            .filter(|&j| row[j].is_positive())
            .reduce(|best, j| if self.less(r, j, best) { j } else { best })
    }

    fn exchange(&mut self, r: usize, c: usize) {
        let n = self.pos.len();
        for i in &mut self.pos {
            if *i == c {
                *i = n + r;
            } else if *i == n + r {
                *i = c;
            }
        }
    }

    fn pivot(&mut self, r: usize, c: usize) {
        let end = self.width() - 1;
        self.exchange(r, c);
        let pivot = &mut self.rows[r];
        pivot.swap(c, end);
        for (j, x) in pivot[..end].iter_mut().enumerate() {
            if j != c {
                *x = -std::mem::take(x);
            }
        }
        self.rows.eliminate(r, |row, pivot| {
            if row[c].is_zero() {
                return;
            }
            let scale = std::mem::take(&mut row[c]);
            for (x, y) in row[..end].iter_mut().zip(pivot) {
                *x = &*x * &pivot[end] + &scale * y;
            }
            row[end] *= &pivot[end];
            normalize(row);
        });
        debug_assert!((0..self.pos.len()).all(|j| self.positive(j)));
    }

    fn positive(&self, j: usize) -> bool {
        let n = self.pos.len();
        self.pos.iter().find_map(|&i| {
            if i < n {
                (i == j).then_some(true)
            } else {
                let v = &self.rows[i - n][j];
                (!v.is_zero()).then(|| v.is_positive())
            }
        }) == Some(true)
    }

    // Integrality requires sum((a mod d) y) = (-b mod d) + k d.
    // Since y >= 0, k is a nonnegative integer. The new row is k.
    // Return the row of the fractional coordinate too.
    fn cut(&self) -> Option<(usize, Vec<Int>)> {
        let (n, end) = (self.pos.len(), self.width() - 2);
        let i = self.pos.iter().filter_map(|i| i.checked_sub(n)).find(|&i| {
            let x = &self.rows[i];
            x[n..end].iter().any(|b| !b.is_multiple_of(&x[end + 1]))
        })?;
        let x = &self.rows[i];
        let d = &x[end + 1];
        let mut row = Vec::with_capacity(end + 2);
        row.extend(x[..n].iter().map(|a| a.mod_floor(d)));
        row.extend(x[n..end].iter().map(|b| -(-b).mod_floor(d)));
        row.extend([Int::zero(), d.clone()]);
        Some((i, row))
    }

    /// The first row with a negative value.
    fn leaving(&self) -> Option<usize> {
        let n = self.pos.len();
        self.rows
            .rows()
            .position(|x| x[n + 1].is_negative() || (x[n + 1].is_zero() && x[n].is_negative()))
    }

    fn solve(mut self, budget: &mut usize) -> Result<Answer> {
        let n = self.pos.len();
        let initial = self.rows.shape().0;
        let capacity = initial + 32.max(2 * n);
        loop {
            while let Some(i) = self.leaving() {
                let Some(j) = self.entering(i) else { return Ok(Answer::Empty) };
                if *budget == 0 {
                    return Ok(Answer::Limit);
                }
                crate::runtime::charge(crate::Work::Pivot)?;
                *budget -= 1;
                self.pivot(i, j);
            }
            let Some((_, row)) = self.cut() else { break };
            if self.rows.shape().0 == capacity {
                return Ok(Answer::Limit);
            }
            crate::runtime::charge(crate::Work::Cut)?;
            self.rows.push_row(row);
        }
        #[cfg(feature = "allocation-metrics")]
        eprintln!("lex_cuts={}", self.rows.shape().0 - initial);
        let mut point = Vec::with_capacity(n);
        for &i in &self.pos {
            if i < n || self.rows[i - n][n + 1] != self.rows[i - n][n + 2] {
                return Ok(Answer::Unbounded);
            }
            let x = &self.rows[i - n];
            point.push(&x[n] / &x[n + 2]);
        }
        Ok(Answer::Point(point))
    }
}

fn ordered<'a>(
    dim: usize,
    rows: impl Iterator<Item = &'a [Int]>,
    budget: &mut usize,
) -> Result<Answer> {
    let answer = Tableau::new(dim, 1, rows).solve(budget);
    #[cfg(feature = "allocation-metrics")]
    eprintln!("lex_pivots={}", super::PIVOTS - *budget);
    answer
}

/// The lexicographic minimum of all coordinates by the ordered simplex, within its own cap.
pub(crate) fn coordinate_minimum(dim: usize, rows: &[Vec<Int>]) -> Result<Answer> {
    ordered(dim, rows.iter().map(Vec::as_slice), &mut { super::PIVOTS })
}
