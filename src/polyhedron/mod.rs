//! Closed rational polyhedra. Homogenization turns points into rays with
//! positive last coordinate, and recession directions into rays at infinity.
mod bounded;
mod finite;
mod hull;
pub(crate) mod lattice;
mod projection;
pub(crate) mod width;
use crate::linear::integer::{self, IntegerProgram};
use crate::matrix::{dot, negate, unit};
use crate::runtime::{Traversal, Workspace};
use crate::{Error, Int, LimitReason, Matrix, Optimum, Rational, Result, Simplex, invalid};
use num_integer::Integer;
use num_traits::{One, Signed, Zero};
use smallvec::SmallVec;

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

/// The rows that vanish on a ray, one bit for each.
#[derive(Clone, Default)]
struct Face(SmallVec<[u64; 2]>);

impl Face {
    fn insert(&mut self, row: usize) {
        let word = row / 64;
        if self.0.len() <= word {
            self.0.resize(word + 1, 0);
        }
        self.0[word] |= 1 << (row % 64);
    }

    fn intersection(&self, other: &Self) -> Self {
        Self(self.0.iter().zip(&other.0).map(|(a, b)| a & b).collect())
    }

    fn is_subset(&self, other: &Self) -> bool {
        let words = other.0.iter().copied().chain(std::iter::repeat(0));
        self.0.iter().zip(words).all(|(a, b)| a & !b == 0)
    }
}

/// The points on which each of the first `rows` inequalities is nonnegative.
struct Cone {
    rows: usize,
    lines: Vec<Vector>,
    rays: Vec<Vector>,
    /// The face of each ray.
    faces: Vec<Face>,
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
        let visits = Traversal::default();
        Self { rows: 0, lines, rays: vec![], faces: vec![], visits, limit, workspace }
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

    /// Add the row `a`.
    fn clip(&mut self, a: &[Int]) -> Result<()> {
        let row = self.rows;
        self.rows += 1;
        self.visits.add(self.lines.len() + self.rays.len())?;
        if let Some(i) = self.lines.iter().position(|l| !dot(l, a).is_zero()) {
            self.orient(i, a, row);
            return Ok(());
        }
        let signs: Vec<_> = self.rays.iter().map(|v| dot(v, a)).collect();
        for (face, sign) in self.faces.iter_mut().zip(&signs) {
            if sign.is_zero() {
                face.insert(row);
            }
        }
        if signs.iter().any(Signed::is_negative) { self.cross(a, row, &signs) } else { Ok(()) }
    }

    // Line `i` leaves the hyperplane of `a`. Its positive half becomes a ray in all earlier
    // hyperplanes, and the other vectors move along it into the new one.
    fn orient(&mut self, i: usize, a: &[Int], row: usize) {
        let mut p = self.lines.swap_remove(i);
        if dot(&p, a).is_negative() {
            p = negate(&p);
        }
        for v in self.lines.iter_mut().chain(&mut self.rays) {
            *v = intersect(v, &p, a);
        }
        for face in &mut self.faces {
            face.insert(row);
        }
        let mut face = Face::default();
        (0..row).for_each(|earlier| face.insert(earlier));
        self.rays.push(p);
        self.faces.push(face);
    }

    // Replace the rays on the negative side by the crossings of `a` with the edges to them.
    fn cross(&mut self, a: &[Int], row: usize, signs: &[Int]) -> Result<()> {
        let adjacency = self.rays.len().saturating_mul(row);
        self.visits.add(adjacency)?;
        let mut extra = signs.iter().filter(|s| !s.is_negative()).count();
        self.reserve(a.len(), extra, adjacency)?;
        let (mut next, mut faces) = (Vec::new(), Vec::new());
        for (i, s) in signs.iter().enumerate() {
            if !s.is_negative() {
                next.push(self.rays[i].clone());
                faces.push(self.faces[i].clone());
            }
            if !s.is_positive() {
                continue;
            }
            for (j, _) in signs.iter().enumerate().filter(|(_, t)| t.is_negative()) {
                let mut face = self.faces[i].intersection(&self.faces[j]);
                if !self.adjacent(i, j, &face)? {
                    continue;
                }
                extra += 1;
                self.reserve(a.len(), extra, adjacency)?;
                next.push(intersect(&self.rays[j], &self.rays[i], a));
                face.insert(row);
                faces.push(face);
                if matches!(self.limit, RayLimit::Ordinary) && next.len() > MAX_RAYS {
                    return Err(Error::Limit(LimitReason::ExtremeRays));
                }
            }
        }
        (self.rays, self.faces) = (next, faces);
        self.reserve(a.len(), 0, 0)
    }

    // Adjacent extreme rays share a face containing no third ray.
    fn adjacent(&mut self, i: usize, j: usize, shared: &Face) -> Result<bool> {
        for (k, face) in self.faces.iter().enumerate() {
            self.visits.step()?;
            if k != i && k != j && shared.is_subset(face) {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn from_rows_with(dim: usize, rows: &[Vector], limit: RayLimit) -> Result<Self> {
        let mut cone = Self::new(dim);
        if let RayLimit::Request = limit {
            let cells = dim.checked_mul(dim).ok_or(Error::ALLOCATION)?;
            cone.workspace = Workspace::for_model(cells)?;
            cone.workspace.resize(cells)?;
            cone.limit = limit;
        }
        for row in rows {
            cone.clip(row)?;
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
    /// The least value of a linear form over the integer points, with a point that attains it.
    /// The form has one coefficient per axis. The search is complete: only an active
    /// [`Request`](crate::Request) can leave the question undecided.
    ///
    /// ```
    /// use icosa::{Optimum, Polyhedron};
    /// // 2x + 2y >= 7 with x, y >= 0.
    /// let rows = [[1, 0, 0], [0, 1, 0], [2, 2, -7]].map(|row| row.map(Into::into).to_vec());
    /// let region = Polyhedron::new(2, rows.to_vec())?;
    /// let least = region.minimize_integer(&[6.into(), 5.into()])?;
    /// assert_eq!(least, Optimum::Finite { value: 20.into(), point: vec![0.into(), 4.into()] });
    /// # Ok::<(), icosa::Error>(())
    /// ```
    pub fn minimize_integer(&self, objective: &[Int]) -> Result<Optimum<Int>> {
        if objective.len() != self.dim {
            return Err(invalid("wrong objective dimension"));
        }
        IntegerProgram::new(self.dim, self.rows.clone())?.minimum(objective)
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

    // The rational hull of homogeneous generators.
    fn dual(dim: usize, rows: &[Vector]) -> Result<Self> {
        let mut dual = Cone::from_rows_with(dim + 1, rows, RayLimit::Ordinary)?.into_rows();
        dual.retain(|r| r[dim].is_negative() || r[..dim].iter().any(|x| !x.is_zero()));
        Self::new(dim, dual)
    }

    /// Test containment over rationals by optimizing each candidate facet.
    pub fn is_subset(&self, other: &Self) -> Result<bool> {
        if self.dim != other.dim {
            return Err(invalid("incompatible polyhedron dimensions"));
        }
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

    /// Apply y = A x + b over the rationals. Each matrix row contains one output form [Aᵢ, bᵢ].
    /// Use [`Set::project`](crate::Set::project) to keep integer holes.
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
}

pub(crate) fn projected_moment(
    p: &Polyhedron,
    map: &Matrix,
    axes: &[usize],
) -> Result<Option<Int>> {
    match bounded::classify(p)? {
        bounded::Domain::Empty => Ok(Some(Int::ZERO)),
        bounded::Domain::Unbounded => Ok(None),
        bounded::Domain::Bounded => projection::image(p, map)?.moment(axes).map(Some),
    }
}
