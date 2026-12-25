//! Closed rational polyhedra. Homogenization turns points into rays with
//! positive last coordinate, and recession directions into rays at infinity.
// Statistics and forced execution exist only in diagnostic builds.
macro_rules! record {
    ($update:expr) => {
        #[cfg(icosa_diagnostics)]
        crate::projection_reference::record($update);
    };
}

#[cfg(icosa_diagnostics)]
use crate::projection_reference::phase;
#[cfg(not(icosa_diagnostics))]
fn phase<T>(_: &str, result: Result<T>) -> Result<T> {
    result
}

mod bounded;
mod finite;
mod hull;
pub(crate) mod lattice;
mod projection;
#[cfg(icosa_diagnostics)]
pub(crate) mod trial;
pub(crate) mod width;
use crate::linear::integer::{self, IntegerProgram};
use crate::matrix::{dot, negate, unit};
use crate::runtime::{Traversal, Workspace};
use crate::{Error, Int, LimitReason, Matrix, Optimum, Rational, Result, Simplex, invalid};
use num_integer::Integer;
use num_traits::{One, Signed, Zero};
use std::collections::BTreeSet;

type Vector = Vec<Int>;
/// The integers from the first end to the second.
pub(crate) type Interval = (Int, Int);

const MAX_RAYS: usize = 65_536;

#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct Generators {
    pub vertices: Vec<Vec<Rational>>,
    pub rays: Vec<Vector>,
    pub lines: Vec<Vector>,
}

#[derive(Clone, Debug)]
pub struct Polyhedron {
    dim: usize,
    rows: Vec<Vector>,
}

fn primitive(mut v: Vector) -> Vector {
    let g = v.iter().fold(Int::zero(), |a, b| a.gcd(b));
    if g > Int::one() {
        for x in &mut v {
            *x /= &g;
        }
    }
    v
}

/// The extrema of a linear form over a box. The form can have more columns than the box.
pub(crate) fn range(row: &[Int], bounds: &[Interval]) -> Interval {
    let (mut lo, mut hi) = (Int::ZERO, Int::ZERO);
    for (x, (a, b)) in row.iter().zip(bounds) {
        let (small, large) = if x.is_negative() { (b, a) } else { (a, b) };
        lo += x * small;
        hi += x * large;
    }
    (lo, hi)
}

fn intersect(v: &[Int], p: &[Int], a: &[Int]) -> Vector {
    let (positive, negative) = (dot(p, a), dot(v, a));
    primitive(v.iter().zip(p).map(|(r, s)| r * &positive - s * &negative).collect())
}

/// The bound on the storage of a double description.
#[derive(Clone, Copy)]
enum RayLimit {
    /// At most `MAX_RAYS` rays.
    Ordinary,
    /// Lines, rays, adjacency and intersections reserve request workspace.
    Request,
}

struct Cone {
    lines: Vec<Vector>,
    rays: Vec<Vector>,
    visits: Traversal,
    limit: RayLimit,
    workspace: Workspace,
}

impl Cone {
    fn is_empty(&self) -> bool {
        self.rays.is_empty()
    }

    // The empty cone when no ray has a positive coordinate `axis`.
    fn reaching(self, axis: usize) -> Self {
        if self.rays.iter().any(|r| r[axis].is_positive()) { self } else { Self::new(0) }
    }

    // A bounded affine section has only rays at positive height.
    fn bounded_vertices(self, dim: usize) -> Option<Vec<Vector>> {
        (self.lines.is_empty() && self.rays.iter().all(|r| !r[dim].is_zero())).then_some(self.rays)
    }

    fn new(dim: usize) -> Self {
        let lines = Matrix::identity(dim).rows().map(<[Int]>::to_vec).collect();
        let (limit, workspace) = (RayLimit::Ordinary, Workspace::default());
        Self { lines, rays: vec![], visits: Traversal::default(), limit, workspace }
    }

    // Reserve the lines and rays, `extra` more vectors and `adjacency` cells.
    fn reserve(&mut self, dim: usize, extra: usize, adjacency: usize) -> Result<()> {
        let vectors = self.lines.len().checked_add(self.rays.len());
        let cells = vectors.and_then(|v| v.checked_add(extra)?.checked_mul(dim));
        let cells = cells.and_then(|c| c.checked_add(adjacency)).ok_or(Error::ALLOCATION)?;
        self.workspace.resize(cells)
    }

    fn into_rows(mut self) -> Vec<Vector> {
        self.rays.extend(self.lines.into_iter().flat_map(|line| [negate(&line), line]));
        self.rays
    }
    fn clip(&mut self, a: &[Int], prior: &[Vector]) -> Result<()> {
        self.visits.add(self.lines.len() + self.rays.len())?;
        if let Some(i) = self.lines.iter().position(|l| !dot(l, a).is_zero()) {
            let mut p = self.lines.swap_remove(i);
            if dot(&p, a).is_negative() {
                p = negate(&p);
            }
            for v in self.lines.iter_mut().chain(&mut self.rays) {
                *v = intersect(v, &p, a);
            }
            self.rays.push(p);
            return Ok(());
        }
        let signs: Vec<_> = self.rays.iter().map(|v| dot(v, a)).collect();
        if !signs.iter().any(Signed::is_negative) {
            return Ok(());
        }
        let adjacency = self.rays.len().saturating_mul(prior.len());
        self.visits.add(adjacency)?;
        let mut extra = signs.iter().filter(|s| !s.is_negative()).count();
        self.reserve(a.len(), extra, adjacency)?;
        let active: Vec<BTreeSet<_>> = self
            .rays
            .iter()
            .map(|v| {
                prior
                    .iter()
                    .enumerate()
                    .filter_map(|(i, r)| dot(v, r).is_zero().then_some(i))
                    .collect()
            })
            .collect();
        let mut next = Vec::new();
        for (i, s) in signs.iter().enumerate() {
            if !s.is_negative() {
                next.push(self.rays[i].clone());
            }
            if !s.is_positive() {
                continue;
            }
            'pair: for (j, _) in signs.iter().enumerate().filter(|(_, t)| t.is_negative()) {
                // Adjacent extreme rays share a face containing no third ray.
                for (k, f) in active.iter().enumerate() {
                    self.visits.step()?;
                    if k != i && k != j && active[i].intersection(&active[j]).all(|h| f.contains(h))
                    {
                        continue 'pair;
                    }
                }
                extra += 1;
                self.reserve(a.len(), extra, adjacency)?;
                next.push(intersect(&self.rays[j], &self.rays[i], a));
                if matches!(self.limit, RayLimit::Ordinary) && next.len() > MAX_RAYS {
                    return Err(Error::Limit(LimitReason::ExtremeRays));
                }
            }
        }
        self.rays = next;
        self.reserve(a.len(), 0, 0)
    }
    fn from_rows_with(dim: usize, rows: &[Vector], limit: RayLimit) -> Result<Self> {
        let mut cone = Self::new(dim);
        if let RayLimit::Request = limit {
            let cells = dim.checked_mul(dim).ok_or(Error::ALLOCATION)?;
            cone.workspace = Workspace::for_model(cells)?;
            cone.workspace.resize(cells)?;
            cone.limit = limit;
        }
        for (i, r) in rows.iter().enumerate() {
            cone.clip(r, &rows[..i])?;
        }
        Ok(cone)
    }
}

impl Polyhedron {
    // The point has zero in the open column. Each inequality supplies
    // a constant test or a rounded endpoint of the remaining interval.
    pub(crate) fn integer_interval(
        &self,
        axis: usize,
        point: &[Int],
        range: Interval,
    ) -> Option<Interval> {
        let (mut lo, mut hi) = range;
        for row in self.rows() {
            let rest = dot(row, point) + &row[self.dim];
            let c = &row[axis];
            if c.is_negative() {
                hi = hi.min((-rest).div_floor(c));
            } else if c.is_positive() {
                lo = lo.max((-rest).div_ceil(c));
            } else if rest.is_negative() {
                return None;
            }
            if lo > hi {
                return None;
            }
        }
        Some((lo, hi))
    }

    /// Rows have the same layout as in [Simplex].
    pub fn new(dim: usize, rows: Vec<Vector>) -> Result<Self> {
        if rows.iter().any(|r| r.len() != dim + 1) {
            return Err(invalid("wrong halfspace dimension"));
        }
        Ok(Self { dim, rows })
    }
    pub fn dimension(&self) -> usize {
        self.dim
    }
    pub fn rows(&self) -> &[Vector] {
        &self.rows
    }
    pub fn simplex(&self) -> Simplex {
        let mut lp = Simplex::new(self.dim);
        for row in &self.rows {
            lp.constrain(row).unwrap();
        }
        lp
    }
    /// The rational relaxation without a pivot cap. Its pivots still charge the request.
    pub(crate) fn relaxation(&self) -> Result<Simplex> {
        integer::relaxation(self.dim, &self.rows)
    }
    /// An integer point, if there is one.
    pub(crate) fn integer_point(&self) -> Result<Option<Vector>> {
        IntegerProgram::new(self.dim, self.rows.clone())?.point()
    }

    // Keep homogeneous coordinates for duality and affine transformations.
    // A cone with no positive time coordinate has no affine section.
    fn cone_with(&self, limit: RayLimit) -> Result<Cone> {
        let mut rows = self.rows.clone();
        rows.push(unit(self.dim + 1, self.dim));
        Ok(Cone::from_rows_with(self.dim + 1, &rows, limit)?.reaching(self.dim))
    }
    fn cone(&self) -> Result<Cone> {
        self.cone_with(RayLimit::Ordinary)
    }
    /// Whether every rational coordinate is bounded. Empty polyhedra are bounded.
    pub fn is_bounded(&self) -> Result<bool> {
        Ok(self.cone()?.bounded_vertices(self.dim).is_some())
    }

    pub fn generators(&self) -> Result<Generators> {
        let cone = self.cone()?;
        let mut out = Generators::default();
        for mut v in cone.rays {
            let d = v.pop().unwrap();
            if d.is_zero() {
                out.rays.push(v);
            } else {
                out.vertices.push(v.into_iter().map(|x| Rational::new(x, d.clone())).collect());
            }
        }
        for mut v in cone.lines {
            v.pop();
            out.lines.push(v);
        }
        Ok(out)
    }

    /// Coefficient cone of all affine forms nonnegative on this polyhedron.
    /// These are the inequalities obtained by eliminating the nonnegative
    /// multipliers in the affine Farkas lemma.
    pub fn farkas(&self) -> Result<Self> {
        let mut rows = self.cone()?.into_rows();
        for row in &mut rows {
            row.push(Int::zero());
        }
        Self::new(self.dim + 1, rows)
    }

    pub fn from_generators(dim: usize, g: &Generators) -> Result<Self> {
        if g.vertices.is_empty() && (!g.rays.is_empty() || !g.lines.is_empty()) {
            return Err(invalid("directions require a base point"));
        }
        Self::dual(dim, &g.homogeneous())
    }

    fn dual(dim: usize, rows: &[Vector]) -> Result<Self> {
        if rows.iter().any(|r| r.len() != dim + 1) {
            return Err(invalid("wrong generator dimension"));
        }
        let mut dual = Cone::from_rows_with(dim + 1, rows, RayLimit::Ordinary)?.into_rows();
        dual.retain(|r| r[dim].is_negative() || r[..dim].iter().any(|x| !x.is_zero()));
        Self::new(dim, dual)
    }

    pub fn intersection(&self, other: &Self) -> Result<Self> {
        self.compatible(other)?;
        Self::new(self.dim, self.rows.iter().chain(&other.rows).cloned().collect())
    }

    fn compatible(&self, other: &Self) -> Result<()> {
        if self.dim != other.dim {
            return Err(invalid("incompatible polyhedron dimensions"));
        }
        Ok(())
    }

    /// Test containment over rationals by optimizing each candidate facet.
    pub fn is_subset(&self, other: &Self) -> Result<bool> {
        self.compatible(other)?;
        let mut lp = self.relaxation()?;
        for r in &other.rows {
            match lp.maximize(&negate(&r[..self.dim]))? {
                Optimum::Empty => return Ok(true),
                Optimum::Finite { value, .. }
                    if value <= Rational::from_integer(r[self.dim].clone()) => {}
                _ => return Ok(false),
            }
        }
        Ok(true)
    }

    /// Remove implied halfspaces, retaining one copy of duplicate facets.
    pub fn simplify(&self) -> Result<Self> {
        let mut kept = self.clone();
        for i in (0..self.rows.len()).rev() {
            let row = kept.rows.swap_remove(i);
            let constraint = Self::new(self.dim, vec![row])?;
            if !kept.is_subset(&constraint)? {
                kept.rows.extend(constraint.rows);
            }
        }
        Ok(kept)
    }

    /// Apply y = A x + b. Each matrix row contains one output form [Aᵢ, bᵢ].
    pub fn image(&self, map: &Matrix) -> Result<Self> {
        let (dim, width) = map.shape();
        if width != self.dim + 1 {
            return Err(invalid("wrong affine input dimension"));
        }
        let generators = self.cone()?.into_rows();
        let images = generators.iter().map(|v| {
            map.rows().map(|form| dot(form, v)).chain([v[self.dim].clone()]).collect::<Vector>()
        });
        Self::dual(dim, &images.collect::<Vec<_>>())
    }

    /// Exact rational coordinate projection. Use [`Set::project`](crate::Set::project) for integer holes.
    pub fn project(&self, axis: usize) -> Result<Self> {
        if axis >= self.dim {
            return Err(invalid("projection axis outside polyhedron"));
        }
        let mut map = Matrix::zeros(self.dim - 1, self.dim + 1);
        for i in 0..self.dim - 1 {
            map[i][i + usize::from(i >= axis)] = Int::one();
        }
        self.image(&map)
    }

    /// Substitute y = A x + b into the defining inequalities.
    pub fn preimage(&self, map: &Matrix) -> Result<Self> {
        let (dim, width) = map.shape();
        if dim != self.dim || width == 0 {
            return Err(invalid("wrong affine output dimension"));
        }
        let columns = map.transpose();
        let rows = self.rows.iter().map(|row| {
            let mut pulled: Vector = columns.rows().map(|column| dot(column, row)).collect();
            pulled[width - 1] += &row[dim];
            primitive(pulled)
        });
        Self::new(width - 1, rows.collect())
    }

    /// Smallest closed convex polyhedron containing both operands.
    pub fn hull(&self, other: &Self) -> Result<Self> {
        self.compatible(other)?;
        let mut rows = self.cone()?.into_rows();
        rows.extend(other.cone()?.into_rows());
        Self::dual(self.dim, &rows)
    }
}

impl Generators {
    fn homogeneous(&self) -> Vec<Vector> {
        let points = self.vertices.iter().map(|v| -> Vector {
            let d = v.iter().fold(Int::one(), |g, x| g.lcm(x.denom()));
            v.iter().map(|x| (x * &d).to_integer()).chain([d.clone()]).collect()
        });
        let opposite = self.lines.iter().map(|v| negate(v));
        let directions = self.rays.iter().chain(&self.lines).cloned().chain(opposite);
        points.chain(directions.map(|v| [v, vec![Int::zero()]].concat())).collect()
    }
}

pub(crate) fn projected_moment(
    p: &Polyhedron,
    map: &Matrix,
    axes: &[usize],
) -> Result<Option<Int>> {
    match phase("admission", bounded::classify(p))? {
        bounded::Domain::Empty => return Ok(Some(Int::ZERO)),
        bounded::Domain::Unbounded => return Ok(None),
        bounded::Domain::Bounded => {}
    }
    let image = phase("image", projection::image(p, map))?;
    let value = phase("moment", image.moment(axes))?;
    #[cfg(icosa_diagnostics)]
    if axes.is_empty() && crate::projection_reference::checking() {
        let n = map.shape().0;
        let mut drop = Matrix::identity(n);
        drop.insert_column(n);
        drop.pop_row();
        let shorter = image.push(&drop)?;
        let scalar = shorter.push(&Matrix::zeros(0, drop.shape().0 + 1))?;
        if scalar.moment(&[])? != value {
            return Err(invalid("inconsistent scalar specialization"));
        }
    }
    Ok(Some(value))
}
