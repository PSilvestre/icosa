//! Complete integer search over a conjunction of rows [a..., b] meaning
//! a·x + b >= 0, after Lenstra, Lovász and Scarf, and Cook, Rutherford, Scarf
//! and Shallcross. Equalities are solved through the Hermite form. A recession
//! cone is split off by a unimodular change of coordinates, so the search
//! proper meets only bounded polytopes without implicit equalities. There,
//! generalized basis reduction finds a direction of small width and the search
//! branches over its integer values. A short branch and bound comes first and
//! settles the easy systems. See `docs/proofs/integer-search.md`.
use super::{AtomicUsize, Optimum, Simplex, optimum};
use crate::matrix::{dot, negate, unit};
use crate::runtime::Workspace;
use crate::{Error, Int, LimitReason, Matrix, Rational as Q, Result};
use num_integer::Integer;
use num_traits::{One, Signed, Zero};
use std::collections::{BTreeMap, BTreeSet};

type Row = Vec<Int>;

/// The pivots spent on branching before the complete search starts. Branching settles
/// most small systems for less than one basis reduction, but need not end.
const BRANCH_PIVOTS: usize = 256;
const BRANCH_CAPS: &[LimitReason] = &[LimitReason::SimplexPivots, LimitReason::IntegerBranches];
const NO_WIDTH: &str = "integer search met an empty or unbounded polytope";

/// The integer points of a conjunction of rows. Equalities are solved first,
/// which leaves no residue to hide an integral vertex.
pub(crate) struct IntegerProgram {
    /// x = origin + columnsᵀ·z, unless the rows have no equality.
    lattice: Option<(Row, Matrix)>,
    free: Free,
}

impl IntegerProgram {
    pub(crate) fn new(dim: usize, rows: Vec<Row>) -> Result<Self> {
        let solved = equality_lattice(dim, &rows)?;
        if solved.as_ref().is_some_and(|(_, basis, _)| basis.shape().1 == dim) {
            return Ok(Self { lattice: None, free: Free::new(dim, rows)? });
        }
        let reduced = solved
            .and_then(|(origin, basis, rest)| Some((origin, basis.transpose(), tighten(rest)?)));
        let (origin, columns, rows) = reduced.unwrap_or_else(|| {
            let contradiction = vec![-Int::one()];
            (vec![Int::zero(); dim], Matrix::zeros(0, dim), vec![contradiction])
        });
        let free = Free::new(columns.shape().0, rows)?;
        Ok(Self { lattice: Some((origin, columns)), free })
    }

    /// The program with more rows. It starts from the solved relaxation.
    pub(crate) fn restrict(&self, more: impl IntoIterator<Item = Row>) -> Result<Self> {
        let reduced = |row: Row| match &self.lattice {
            Some((origin, columns)) => substitute(&row, origin, columns),
            None => row,
        };
        let free = self.free.restrict(more.into_iter().map(reduced))?;
        Ok(Self { lattice: self.lattice.clone(), free })
    }

    pub(crate) fn point(&mut self) -> Result<Option<Row>> {
        let z = self.free.point()?;
        Ok(match &self.lattice {
            Some((origin, columns)) => z.map(|z| columns.combine(origin.clone(), &z)),
            None => z,
        })
    }

    /// The least value of `objective`·x over the integer points, with a witness.
    pub(crate) fn minimum(&mut self, objective: &[Int]) -> Result<Optimum<Int>> {
        let Some((origin, columns)) = &self.lattice else { return self.free.minimum(objective) };
        let mut reduced = substitute(&[objective, &[Int::zero()]].concat(), origin, columns);
        let offset = reduced.pop().unwrap_or_default();
        Ok(match self.free.minimum(&reduced)? {
            Optimum::Finite { value, point } => Optimum::Finite {
                value: value + offset,
                point: columns.combine(origin.clone(), &point),
            },
            other => other,
        })
    }
}

/// Integer points of rows over free coordinates. Queries share one rational
/// relaxation, which keeps its basis and its valid cuts between them.
struct Free {
    rows: Vec<Row>,
    relaxation: Simplex,
}

impl Free {
    fn new(dim: usize, rows: Vec<Row>) -> Result<Self> {
        Ok(Self { relaxation: relaxation(dim, &rows)?, rows })
    }

    fn restrict(&self, more: impl IntoIterator<Item = Row>) -> Result<Self> {
        let mut out = Self { rows: self.rows.clone(), relaxation: self.relaxation.try_clone()? };
        for row in more {
            out.relaxation.constrain(&row)?;
            out.rows.push(row);
        }
        Ok(out)
    }

    /// The vertex of the relaxation when it is integral, and otherwise any point.
    fn point(&mut self) -> Result<Option<Row>> {
        Ok(match self.minimum(&vec![Int::zero(); self.relaxation.dictionary.dim])? {
            Optimum::Finite { point, .. } => Some(point),
            _ => None,
        })
    }

    /// A relaxation unbounded below with an integer point is unbounded over the
    /// integers too, because both have the same recession cone.
    fn minimum(&mut self, objective: &[Int]) -> Result<Optimum<Int>> {
        let lp = &mut self.relaxation;
        let opposite = negate(objective);
        let branches = AtomicUsize::new(BRANCH_PIVOTS);
        match optimum(super::integer(&mut lp.dictionary, &opposite, &lp.budget, &branches)) {
            Ok(Optimum::Finite { value, point }) => {
                return Ok(Optimum::Finite { value: -value, point });
            }
            Err(error) if error.hit_cap(BRANCH_CAPS) => (),
            settled => return settled,
        }
        let Some(mut witness) = search(objective.len(), &self.rows)? else {
            return Ok(Optimum::Empty);
        };
        let content = objective.iter().fold(Int::zero(), |g, c| g.gcd(c));
        if content.is_zero() {
            return Ok(Optimum::Finite { value: Int::zero(), point: witness });
        }
        let Optimum::Finite { value: relaxed, .. } = lp.maximize(&opposite)? else {
            return Ok(Optimum::Unbounded);
        };
        // Every value of step·x is an integer at least the relaxed bound. Gallop
        // up from that bound until a point is found, then halve the remaining gap.
        let step: Row = objective.iter().map(|c| c / &content).collect();
        let mut lower = (-relaxed / Q::from_integer(content.clone())).ceil().to_integer();
        let mut upper = dot(&step, &witness);
        let mut width = Int::one();
        while lower < upper {
            let last: Int = &lower + width.clone().min((&upper - &lower + 1) / 2) - 1;
            let slice = between(&step, &lower, last.clone());
            if let Some(point) = self.restrict(slice)?.point()? {
                upper = dot(&step, &point);
                witness = point;
            } else {
                lower = last + 1;
                width *= 2;
            }
        }
        Ok(Optimum::Finite { value: upper * content, point: witness })
    }
}

/// The integer solutions `origin + basis·z` of the equalities among the rows,
/// which are the pairs of opposite rows, and the other rows over `z`. `None`
/// when the equalities have no integer solution.
pub(crate) fn equality_lattice(
    dim: usize,
    rows: &[Row],
) -> Result<Option<(Row, Matrix, Vec<Row>)>> {
    let known: BTreeSet<&Row> = rows.iter().collect();
    let (mut equal, other): (Vec<_>, Vec<_>) =
        rows.iter().partition(|row| known.contains(&negate(row)));
    equal.retain(|row| row.iter().find(|x| !x.is_zero()).is_some_and(Signed::is_positive));
    let mut system = Matrix::zeros(equal.len(), dim);
    for (i, row) in equal.iter().enumerate() {
        system[i].clone_from_slice(&row[..dim]);
    }
    let right: Row = equal.iter().map(|row| -&row[dim]).collect();
    let Some((origin, basis)) = system.solution_lattice(&right)? else { return Ok(None) };
    let columns = basis.transpose();
    let rest = other.into_iter().map(|row| substitute(row, &origin, &columns)).collect();
    Ok(Some((origin, basis, rest)))
}

/// The row over z with x = origin + columnsᵀ·z.
fn substitute(row: &[Int], origin: &[Int], columns: &Matrix) -> Row {
    let (normal, constant) = row.split_at(origin.len());
    let constant = &constant[0] + dot(origin, normal);
    columns.rows().map(|column| dot(column, normal)).chain([constant]).collect()
}

/// The rows of lo <= c·x <= hi.
fn between(c: &[Int], lo: &Int, hi: Int) -> [Row; 2] {
    let (mut at_least, mut at_most) = (c.to_vec(), negate(c));
    at_least.push(-lo);
    at_most.push(hi);
    [at_least, at_most]
}

/// A rational relaxation without a pivot cap. Its pivots still charge the request.
pub(crate) fn relaxation(dim: usize, rows: &[Row]) -> Result<Simplex> {
    let mut lp = Simplex::with_workspace(dim, dim, 0..0, Workspace::default())?;
    lp.set_budget(usize::MAX);
    for row in rows {
        lp.constrain(row)?;
    }
    Ok(lp)
}

// The normals that vanish on the recession cone define a projection to a
// bounded lattice polytope. Every other normal is positive along an integral
// direction of the cone, so a lifted point of that polytope moves along this
// direction into the set.
fn search(dim: usize, rows: &[Row]) -> Result<Option<Row>> {
    let normals: Vec<&[Int]> = rows.iter().map(|row| &row[..dim]).collect();
    let (flat, direction) = recession(dim, &normals)?;
    let kept: Vec<&Row> = rows.iter().zip(&flat).filter(|(_, f)| **f).map(|(row, _)| row).collect();
    let system = Matrix::from_rows(dim, kept.iter().map(|row| &row[..dim]));
    // H = U Eᵀ. With x = Uᵀz the kept rows depend only on the first `rank`
    // coordinates of z. The rows of U after them span the kernel of E, which
    // contains the cone, so those coordinates are left at zero.
    let (h, u) = system.transposed_hermite()?;
    let rank = h.shape().0;
    if rank == dim {
        return bounded(dim, rows.to_vec());
    }
    let projected = kept.iter().enumerate().map(|(j, row)| {
        let mut out: Row = h.rows().map(|x| x[j].clone()).collect();
        out.push(row[dim].clone());
        out
    });
    let Some(z) = bounded(rank, projected.collect())? else { return Ok(None) };
    let mut point = u.combine(vec![Int::zero(); dim], &z);
    let mut steps = Int::zero();
    for (row, _) in rows.iter().zip(&flat).filter(|(_, f)| !**f) {
        let value = dot(&row[..dim], &point) + &row[dim];
        if value.is_negative() {
            steps = steps.max((-value).div_ceil(&dot(&row[..dim], &direction)));
        }
    }
    for (x, d) in point.iter_mut().zip(&direction) {
        *x += &steps * d;
    }
    Ok(Some(point))
}

// The rows whose normals vanish on the cone {d : a·d >= 0}, and an integral
// direction of the cone on which every other normal is positive. With
// 0 <= s_i <= min(1, a_i·d), the largest sum of the s_i sets s_i = 1 exactly
// for the normals positive somewhere on the cone: a multiple of a relative
// interior direction makes all of those at least one together.
fn recession(dim: usize, normals: &[&[Int]]) -> Result<(Vec<bool>, Row)> {
    let m = normals.len();
    let mut lp = Simplex::with_workspace(dim + m, dim, 0..0, Workspace::default())?;
    lp.set_budget(usize::MAX);
    for (i, normal) in normals.iter().enumerate() {
        let mut below = negate(&unit(dim + m + 1, dim + i));
        let mut cap = below.clone();
        below[..dim].clone_from_slice(normal);
        lp.constrain(&below)?;
        cap[dim + m] = Int::one();
        lp.constrain(&cap)?;
    }
    let mut objective = vec![Int::one(); dim + m];
    objective[..dim].fill(Int::zero());
    if !matches!(lp.maximize(&objective)?, Optimum::Finite { .. }) {
        return Err(Error::Internal("the recession program has no optimum"));
    }
    let mut direction = lp.dictionary.numerators();
    direction.truncate(dim);
    let flat = normals.iter().map(|normal| dot(normal, &direction).is_zero()).collect();
    Ok((flat, direction))
}

/// The tightest constant of each primitive normal. Every added row is divided by the content of
/// its normal, and its constant rounded down.
#[derive(Default)]
pub(crate) struct Tightest(BTreeMap<Row, Int>);

impl Tightest {
    /// `false` when a constant row or two opposite rows leave no integer point.
    pub(crate) fn add(&mut self, mut row: Row) -> bool {
        let Some(constant) = row.pop() else { return true };
        let content = row.iter().fold(Int::zero(), |g, x| g.gcd(x));
        if content.is_zero() {
            return !constant.is_negative();
        }
        for x in &mut row {
            *x /= &content;
        }
        let constant = constant.div_floor(&content);
        if self.0.get(&negate(&row)).is_some_and(|other| (other + &constant).is_negative()) {
            return false;
        }
        let least = self.0.entry(row).or_insert_with(|| constant.clone());
        if constant < *least {
            *least = constant;
        }
        true
    }

    /// The rows in the order of their normals.
    pub(crate) fn into_rows(self) -> impl Iterator<Item = Row> {
        self.0.into_iter().map(|(mut row, constant)| {
            row.push(constant);
            row
        })
    }
}

/// The tightest rows, or `None` when they show that there is no integer point.
pub(crate) fn tighten(rows: Vec<Row>) -> Option<Vec<Row>> {
    let mut tightest = Tightest::default();
    rows.into_iter().all(|row| tightest.add(row)).then(|| tightest.into_rows().collect())
}

// An integer point of a bounded polyhedron. Equalities, stated or implied,
// lower the dimension first. Then the rounded interior point is tried.
// Coordinates with one integer value are fixed together, and otherwise the
// slices of a short direction are searched from the middle outwards.
fn bounded(dim: usize, rows: Vec<Row>) -> Result<Option<Row>> {
    crate::runtime::charge(crate::Work::IntegerNode, 1)?;
    let Some(rows) = tighten(rows) else { return Ok(None) };
    let Some((origin, basis, rest)) = equality_lattice(dim, &rows)? else { return Ok(None) };
    if basis.shape().1 < dim {
        let lift = |z: Row| basis.transpose().combine(origin, &z);
        return Ok(bounded(basis.shape().1, rest)?.map(lift));
    }
    if dim == 0 {
        return Ok(Some(Row::new()));
    }
    // Over (x, t) with t >= 0, the rows that vanish on the homogenized cone are
    // the implicit equalities, and t vanishes exactly when there is no point.
    let time = unit(dim + 1, dim);
    let normals: Vec<&[Int]> = rows.iter().map(Vec::as_slice).chain([time.as_slice()]).collect();
    let (flat, interior) = recession(dim + 1, &normals)?;
    if flat[rows.len()] {
        return Ok(None);
    }
    if flat.contains(&true) {
        let equalities = rows.iter().zip(&flat).filter(|(_, f)| **f).map(|(row, _)| negate(row));
        let more: Vec<Row> = rows.iter().cloned().chain(equalities).collect();
        return bounded(dim, more);
    }
    let scale = &interior[dim];
    let double = scale + scale;
    let round = |numerator: &Int| -> Int { (numerator + numerator + scale).div_floor(&double) };
    let rounded: Row = interior[..dim].iter().map(round).collect();
    if rows.iter().all(|row| !(dot(&row[..dim], &rounded) + &row[dim]).is_negative()) {
        return Ok(Some(rounded));
    }
    let mut lp = relaxation(dim, &rows)?;
    let mut axes = Vec::with_capacity(dim);
    for axis in (0..dim).map(|i| unit(dim, i)) {
        let (lo, hi) = range(&mut lp, &axis)?;
        if lo > hi {
            return Ok(None);
        }
        axes.push((&hi - &lo, axis, lo, hi));
    }
    axes.sort_by(|a, b| a.0.cmp(&b.0));
    let single = axes.iter().take_while(|(width, ..)| width.is_zero());
    let fixed: Vec<Row> = single.flat_map(|(_, x, lo, hi)| between(x, lo, hi.clone())).collect();
    if !fixed.is_empty() {
        return bounded(dim, rows.into_iter().chain(fixed).collect());
    }
    let (width, mut direction, mut lo, mut hi) = axes[0].clone();
    if dim > 1 && width > Int::one() {
        direction = reduced(axes.into_iter().map(|(_, axis, ..)| axis).collect(), &rows)?;
        (lo, hi) = range(&mut lp, &direction)?;
        if lo > hi {
            return Ok(None);
        }
    }
    let center = round(&dot(&direction, &interior[..dim])).max(lo.clone()).min(hi.clone());
    let (mut up, mut down) = (center.clone(), &center - 1);
    loop {
        let value = if up <= hi && (down < lo || &up - &center <= &center - &down) {
            up += 1;
            &up - 1
        } else if down >= lo {
            down -= 1;
            &down + 1
        } else {
            return Ok(None);
        };
        let slice = between(&direction, &value, value.clone());
        if let Some(point) = bounded(dim, rows.iter().cloned().chain(slice).collect())? {
            return Ok(Some(point));
        }
    }
}

/// The largest c·x over a bounded nonempty relaxation.
fn maximum(lp: &mut Simplex, c: &[Int]) -> Result<Q> {
    match lp.maximize(c)? {
        Optimum::Finite { value, .. } => Ok(value),
        _ => Err(Error::Internal(NO_WIDTH)),
    }
}

// The integer values of c·x over the bounded relaxation.
fn range(lp: &mut Simplex, c: &[Int]) -> Result<(Int, Int)> {
    let hi = maximum(lp, c)?.floor().to_integer();
    let lo = -maximum(lp, &negate(c))?.floor().to_integer();
    Ok((lo, hi))
}

// [c, −c] over the pairs (x, y).
fn across(c: &[Int]) -> Row {
    c.iter().cloned().chain(c.iter().map(|x| -x)).collect()
}

fn shifted(c: &[Int], mu: &Int, b: &[Int]) -> Row {
    c.iter().zip(b).map(|(x, y)| x + mu * y).collect()
}

// F(c) and the multiplier α of the equality whose rows have the slack ids
// `slack` and `slack + 1`. Without that equality, (c + α b)·(x − y) still
// has the maximum F(c), since every remaining reduced cost is nonpositive.
fn width_and_multiplier(lp: &mut Simplex, c: &[Int], slack: usize) -> Result<(Q, Q)> {
    let Some(cost) = lp.dictionary.cost(&across(c), &lp.budget)? else {
        return Err(Error::Internal(NO_WIDTH));
    };
    let lp = &lp.dictionary;
    let price = |id: usize| match lp.free.iter().position(|&j| j == id) {
        Some(j) => Q::new(-&cost[j], lp.denominator.clone()),
        None => Q::zero(),
    };
    let alpha = price(slack) - price(slack + 1);
    Ok((Q::new(cost[lp.free.len()].clone(), lp.denominator.clone()), alpha))
}

// Generalized basis reduction with factor 3/4 on a bounded full-dimensional
// polytope P, from a unimodular basis. F_i(c) is the largest c·(x − y) for x, y in P with
// b_j·(x − y) = 0 for j < i. The real minimum of μ ↦ F_i(b_{i+1} + μ b_i) is
// F_{i+1}(b_{i+1}), attained at the multiplier α of b_i·(x − y) = 0 there, so
// by convexity the best integer μ is ⌊α⌋ or ⌈α⌉. Returns b_1. A first width
// below one already leaves at most one slice.
fn reduced(mut basis: Vec<Row>, rows: &[Row]) -> Result<Row> {
    let dim = basis.len();
    let zeros = vec![Int::zero(); dim];
    let mut pairs = relaxation(2 * dim, &[])?;
    for row in rows {
        let (normal, constant) = row.split_at(dim);
        pairs.constrain(&[normal, zeros.as_slice(), constant].concat())?;
        pairs.constrain(&[zeros.as_slice(), normal, constant].concat())?;
    }
    // Solve once before any equality, so that slack ids stay fixed.
    let first = maximum(&mut pairs, &across(&basis[0]))?;
    // Each level has the pair program with the earlier vectors fixed, and the width of its
    // own vector there.
    let mut levels = vec![(pairs, first)];
    let three_quarters = Q::new(Int::from(3), Int::from(4));
    while levels.len() < dim && levels[0].1 >= Q::one() {
        crate::runtime::check()?;
        let i = levels.len() - 1;
        let (lp, current) = &mut levels[i];
        let mut fixed = lp.try_clone()?;
        let slack = fixed.dictionary.next_slack;
        let mut equality = across(&basis[i]);
        equality.push(Int::zero());
        fixed.equate(&equality)?;
        let (next, alpha) = width_and_multiplier(&mut fixed, &basis[i + 1], slack)?;
        let mut shift = alpha.floor().to_integer();
        let candidate = if alpha.is_integer() {
            next.clone()
        } else {
            let mut width = |mu: &Int| maximum(lp, &across(&shifted(&basis[i + 1], mu, &basis[i])));
            let low = width(&shift)?;
            let high = width(&(&shift + 1))?;
            if high < low {
                shift += 1;
                high
            } else {
                low
            }
        };
        basis[i + 1] = shifted(&basis[i + 1], &shift, &basis[i]);
        if candidate < &three_quarters * &*current {
            basis.swap(i, i + 1);
            if i == 0 {
                *current = candidate;
            } else {
                levels.pop();
            }
        } else {
            levels.push((fixed, next));
        }
    }
    Ok(basis.swap_remove(0))
}
