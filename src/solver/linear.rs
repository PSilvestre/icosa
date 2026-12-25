//! Lift congruences to one integral quotient each. This lets optimization
//! work on a compact extended formulation even for very large moduli.
use super::difference::intersects;
use super::{Affine, Atom, Bounds, Clause, Formula, Test, check_size, implies, simplify};
use crate::linear::{Answer, coordinate_minimum, integer::IntegerProgram, parametric_minimum};
use crate::matrix::{dot, negate};
use crate::name::{Assignment, Var};
use crate::{Int, Optimum, Polyhedron, Result};
use num_traits::Zero;
use std::collections::BTreeSet;

pub(super) fn dense(expr: &Affine, vars: &[Var], dim: usize) -> Vec<Int> {
    let mut v = Vec::with_capacity(dim + 1);
    v.extend(vars.iter().map(|&x| expr.coefficient(x).cloned().unwrap_or_default()));
    v.resize(dim, Int::zero());
    v.push(expr.intercept().clone());
    v
}

// A parallel bound can put every feasible point strictly on one side
// of the excluded hyperplane. A bound that touches it is insufficient.
fn excludes_zero(row: &[Atom], expr: &Affine) -> bool {
    row.iter().any(|Atom(bound, test)| {
        matches!(test, Test::Nonnegative | Test::Equal)
            && ((bound.terms() == expr.terms() && bound.intercept() < expr.intercept())
                || bound.bound_width(expr).is_some_and(|width| width < Int::ZERO))
    })
}

/// The polyhedra of a clause over the columns `vars`, then one quotient column for each
/// residue test. Only a remaining disequality needs a split.
pub(crate) fn lower(row: &Clause, vars: &[Var]) -> Result<Vec<Polyhedron>> {
    let mut q = vars.len();
    let dim = q + row.iter().filter(|a| matches!(a.1, Test::Divisible(..))).count();
    let mut rows = Vec::with_capacity(row.len());
    let mut splits = Vec::new();
    let mut visits = crate::runtime::Traversal::default();
    for Atom(expr, test) in row {
        if *test == Test::Unequal {
            visits.add(row.len())?;
            if excludes_zero(row, expr) {
                continue;
            }
        }
        let mut v = dense(expr, vars, dim);
        if *test == Test::Nonnegative {
            rows.push(v);
            continue;
        }
        if let Test::Divisible(d, _) = test {
            v[q] = -d;
            q += 1;
        }
        let mut opposite = negate(&v);
        match test {
            Test::Unequal => {
                v[dim] -= 1;
                opposite[dim] -= 1;
                splits.push([v, opposite]);
                continue;
            }
            Test::Divisible(d, false) => {
                v[dim] -= 1;
                opposite[dim] += d - 1;
            }
            _ => {}
        }
        rows.extend([v, opposite]);
    }
    let mut pieces = vec![rows];
    for [above, below] in splits {
        check_size(pieces.len(), 2)?;
        crate::runtime::expansion(pieces.len().saturating_mul(row.len()))?;
        let mut copy = pieces.clone();
        for (piece, opposite) in pieces.iter_mut().zip(&mut copy) {
            piece.push(above.clone());
            opposite.push(below.clone());
        }
        pieces.append(&mut copy);
    }
    pieces.into_iter().map(|r| Polyhedron::new(dim, r)).collect()
}

/// The clause without its disequalities as one polyhedron over `vars` and its quotient columns,
/// and each disequality that a parallel bound does not settle as a row e with e·x + c != 0.
pub(super) fn lift(row: &Clause, vars: &[Var]) -> Result<(Polyhedron, Vec<Vec<Int>>)> {
    let (unequal, kept): (Clause, Clause) = row.iter().cloned().partition(|a| a.1 == Test::Unequal);
    let poly = lower(&kept, vars)?.pop().unwrap();
    let mut excluded = Vec::new();
    let mut visits = crate::runtime::Traversal::default();
    for Atom(expr, _) in &unequal {
        visits.add(row.len())?;
        if !excludes_zero(row, expr) {
            excluded.push(dense(expr, vars, poly.dimension()));
        }
    }
    Ok((poly, excluded))
}

/// The integer points of a polyhedron off every excluded hyperplane.
struct Program {
    integer: IntegerProgram,
    excluded: Vec<Vec<Int>>,
}

impl Program {
    fn new(poly: &Polyhedron, excluded: Vec<Vec<Int>>) -> Result<Self> {
        let integer = IntegerProgram::new(poly.dimension(), poly.rows().to_vec())?;
        Ok(Self { integer, excluded })
    }

    /// The least value of `objective` and a point that attains it.
    /// Only a point on a hyperplane splits the search into the two open sides.
    fn minimum(&mut self, objective: &[Int]) -> Result<Optimum<Int>> {
        let (value, point) = match self.integer.minimum(objective)? {
            // A ray from a point off the hyperplanes meets each of them at most once.
            Optimum::Unbounded if !self.excluded.is_empty() => {
                let some = self.minimum(&vec![Int::zero(); objective.len()])?;
                let occupied = matches!(some, Optimum::Finite { .. });
                return Ok(if occupied { Optimum::Unbounded } else { Optimum::Empty });
            }
            Optimum::Finite { value, point } => (value, point),
            other => return Ok(other),
        };
        let dim = point.len();
        let on = |e: &Vec<Int>| (dot(&e[..dim], &point) + &e[dim]).is_zero();
        let Some(hit) = self.excluded.iter().position(on) else {
            return Ok(Optimum::Finite { value, point });
        };
        let mut excluded = self.excluded.clone();
        let plane = excluded.remove(hit);
        let mut best = Optimum::Empty;
        for sign in [1, -1] {
            let mut side: Vec<Int> = plane.iter().map(|a| a * sign).collect();
            side[dim] -= 1;
            let mut more = vec![side];
            if let Optimum::Finite { value, .. } = &best {
                if objective.iter().all(Zero::is_zero) {
                    break;
                }
                // The other side has to improve on the first.
                more.push(objective.iter().map(|c| -c).chain([value - 1]).collect());
            }
            let integer = self.integer.restrict(more)?;
            match (Self { integer, excluded: excluded.clone() }).minimum(objective)? {
                Optimum::Empty => (),
                Optimum::Unbounded => return Ok(Optimum::Unbounded),
                found @ Optimum::Finite { .. } => best = found,
            }
        }
        Ok(best)
    }
}

fn columns(row: &[Atom]) -> Vec<Var> {
    row.iter().flat_map(|a| a.0.variables()).collect::<BTreeSet<_>>().into_iter().collect()
}

/// Enclose one integer coordinate using the rational relaxation.
pub(super) fn column_bounds(
    lp: &mut crate::Simplex,
    dim: usize,
    i: usize,
) -> Result<Option<Bounds>> {
    let mut obj = vec![Int::zero(); dim];
    let mut end = |sign| {
        obj[i] = Int::from(sign);
        lp.maximize(&obj)
    };
    let max = end(1)?;
    if matches!(max, Optimum::Empty) {
        return Ok(None);
    }
    let floor = |optimum: Optimum<crate::Rational>| match optimum {
        Optimum::Finite { value, .. } => Some(value.floor().to_integer()),
        _ => None,
    };
    let (min, max) = (floor(end(-1)?).map(|n| -n), floor(max));
    Ok((!matches!((&min, &max), (Some(l), Some(h)) if l > h)).then_some(Bounds { min, max }))
}

/// `row` with an equality for each residue test whose form has one multiple of the modulus within
/// the bounds of the row. `None` when a form has no multiple there: the row is empty.
pub(super) fn fix_residues(row: Clause) -> Result<Option<Clause>> {
    if !row.iter().any(|a| matches!(a.1, Test::Divisible(_, true))) {
        return Ok(Some(row));
    }
    crate::runtime::charge(crate::Work::Distance, 1)?;
    // The relaxation without the exclusions encloses the quotient of each residue test.
    let excludes = |a: &&Atom| matches!(a.1, Test::Unequal | Test::Divisible(_, false));
    let relaxed: Clause = row.iter().filter(|a| !excludes(a)).cloned().collect();
    let vars = columns(&row);
    let poly = lower(&relaxed, &vars)?.pop().unwrap();
    let mut lp = poly.relaxation()?;
    let mut quotient = vars.len();
    let mut out = Clause::new();
    for atom in row {
        let Test::Divisible(d, true) = &atom.1 else {
            out.push(atom);
            continue;
        };
        let ends = column_bounds(&mut lp, poly.dimension(), quotient)?;
        quotient += 1;
        match ends {
            Some(Bounds { min: Some(lo), max: Some(hi) }) if lo == hi => {
                let value = Affine::constant(lo * d);
                out.push(Atom::eq(atom.0 - value));
            }
            None => return Ok(None),
            Some(_) => out.push(atom),
        }
    }
    Ok(simplify(out))
}

/// An integer point of the clause by integer search alone.
pub(super) fn sample(row: &Clause) -> Result<Option<Assignment>> {
    let vars = columns(row);
    let (poly, excluded) = lift(row, &vars)?;
    let zero = vec![Int::zero(); poly.dimension()];
    Ok(match Program::new(&poly, excluded)?.minimum(&zero)? {
        // The quotient columns follow the variables of the clause.
        Optimum::Finite { point, .. } => Some(vars.into_iter().zip(point).collect()),
        _ => None,
    })
}

impl Formula {
    /// Project the pieces with infinitely many distinct values of `axes`
    /// for fixed remaining visible coordinates. A finite union is infinite
    /// exactly when one of its pieces is infinite.
    pub(crate) fn infinite_fibers(&self, axes: &[Var]) -> Result<Self> {
        let mut kept = Self::default();
        if axes.is_empty() {
            return Ok(kept);
        }
        for row in &self.0 {
            crate::runtime::charge(crate::Work::Region, 1)?;
            if unbounded_output(row, axes)? {
                kept.0.push(row.clone());
            }
        }
        // Project the original integer tests, including residues and holes.
        // A direction alone says nothing about whether this fiber is occupied.
        kept.project(axes.iter().copied())
    }

    /// Necessary tests for an affine form to be nonnegative on integer points.
    /// A fractional vertex, even in a hidden column, requires further separation.
    pub(crate) fn certificates(&self, axes: &[Var]) -> Result<(BTreeSet<Vec<Int>>, bool)> {
        let mut all = BTreeSet::new();
        let mut incomplete = false;
        let one = Int::from(1);
        let mut vars = axes.to_vec();
        vars.extend(self.names().into_iter().filter(|x| !axes.contains(x)));
        for row in &self.0 {
            for poly in lower(row, &vars)? {
                let cone = poly.farkas()?;
                let d = poly.dimension();
                if !cone.rows().is_empty() && !cone.rows().iter().any(|r| r[d] == one) {
                    // Recession directions constrain the integer hull only
                    // when this particular lifted piece has an integer point.
                    let Some(mut point) = poly.integer_point()? else { continue };
                    point.truncate(axes.len());
                    point.push(one.clone());
                    all.insert(point);
                }
                for r in cone.rows() {
                    if r[d] > one {
                        incomplete = true;
                        continue;
                    }
                    let mut trimmed = r[..axes.len()].to_vec();
                    trimmed.push(r[d].clone());
                    all.insert(trimmed);
                }
            }
        }
        Ok((all, incomplete))
    }

    pub(super) fn linear_bounds(&self, expr: &Affine) -> Result<Option<Bounds>> {
        self.linear_extrema(expr, true)
    }

    /// A maximum query needs no opposite integer solve. A feasible
    /// unbounded piece settles the upper bound for the whole union.
    pub(super) fn linear_maximum(&self, expr: &Affine) -> Result<Option<Int>> {
        crate::runtime::charge(crate::Work::Distance, 1)?;
        super::difference::bounds(&self.0, expr)
            .or_else(|_| self.linear_extrema(expr, false))?
            .map(|b| b.max.ok_or(crate::Error::Unbounded))
            .transpose()
    }

    fn linear_extrema(&self, expr: &Affine, both: bool) -> Result<Option<Bounds>> {
        let mut vars = self.names();
        vars.extend(expr.variables());
        let vars: Vec<_> = vars.into_iter().collect();
        let mut out: Option<Bounds> = None;
        for row in &self.0 {
            let (poly, excluded) = lift(row, &vars)?;
            let dim = poly.dimension();
            let mut objective = dense(expr, &vars, dim);
            objective.pop();
            let negated = negate(&objective);
            let mut points = Program::new(&poly, excluded)?;
            let hi = match points.minimum(&negated)? {
                Optimum::Empty => continue,
                Optimum::Unbounded if !both => return Err(crate::Error::Unbounded),
                Optimum::Unbounded => None,
                Optimum::Finite { value, .. } => Some(expr.intercept() - value),
            };
            let lo = if both { points.minimum(&objective)? } else { Optimum::Unbounded };
            let lo = match lo {
                Optimum::Finite { value, .. } => Some(value + expr.intercept()),
                _ => None,
            };
            Bounds::include(&mut out, lo, hi);
        }
        Ok(out)
    }
}

// At any feasible integer point a rational recession direction can be
// scaled to preserve every residue. Each disequality excludes at most one
// point along that ray unless constant, in which case it stays satisfied.
// Locals may move, but a direction moving only locals adds no visible value.
fn unbounded_output(row: &[Atom], axes: &[Var]) -> Result<bool> {
    let mut vars = axes.to_vec();
    vars.extend(super::locals(row));
    let cone = row
        .iter()
        .filter(|a| matches!(a.1, Test::Equal | Test::Nonnegative))
        .map(|Atom(f, test)| Atom(f.clone().into_linear().1, test.clone()))
        .collect();
    let mut lp = lower(&cone, &vars)?[0].relaxation()?;
    let mut objective = vec![Int::zero(); vars.len()];
    for i in 0..axes.len() {
        for sign in [-1, 1] {
            objective[i] = sign.into();
            if matches!(lp.maximize(&objective)?, Optimum::Unbounded) {
                return Ok(true);
            }
        }
        objective[i] = Int::zero();
    }
    Ok(false)
}

impl Formula {
    /// Restrict the entire union to each successive minimum face. A tail
    /// can be unbounded on a piece already excluded by an earlier axis.
    pub(crate) fn lex_min(&self, axes: &[Var]) -> Result<Option<Vec<Int>>> {
        if let [row] = self.0.as_slice()
            && let Ok(point) = super::difference::minimum(row, axes)
        {
            return Ok(point);
        }
        let mut vars = axes.to_vec();
        vars.extend(self.names().into_iter().filter(|x| !axes.contains(x)));
        let mut programs = Vec::new();
        for row in &self.0 {
            let (poly, excluded) = lift(row, &vars)?;
            if self.0.len() == 1 && excluded.is_empty() && poly.dimension() == axes.len() {
                match coordinate_minimum(axes.len(), poly.rows())? {
                    Answer::Point(point) => return Ok(Some(point)),
                    Answer::Empty => return Ok(None),
                    Answer::Unbounded => return Err(crate::Error::Unbounded),
                    Answer::Limit => crate::runtime::charge(crate::Work::ScalarFallback, 1)?,
                }
            }
            programs.push((poly.dimension(), Program::new(&poly, excluded)?));
        }
        let mut point = Vec::new();
        for i in 0..axes.len().max(1) {
            let mut best = None;
            let mut kept = Vec::new();
            for (dim, mut points) in programs {
                let mut objective = vec![Int::zero(); dim];
                if !axes.is_empty() {
                    objective[i] = Int::from(1);
                }
                let value = match points.minimum(&objective)? {
                    Optimum::Empty => continue,
                    Optimum::Unbounded => return Err(crate::Error::Unbounded),
                    Optimum::Finite { value, .. } => value,
                };
                if best.as_ref().is_some_and(|b| b < &value) {
                    continue;
                }
                if best.as_ref() != Some(&value) {
                    kept.clear();
                }
                if i + 1 < axes.len() {
                    // Keep the face of the minimum, x_i <= value.
                    let mut face = negate(&objective);
                    face.push(value.clone());
                    points.integer = points.integer.restrict([face])?;
                    kept.push((dim, points));
                }
                best = Some(value);
            }
            let Some(min) = best else { return Ok(None) };
            if !axes.is_empty() {
                point.push(min);
            }
            programs = kept;
        }
        Ok(Some(point))
    }
}

/// Clauses with the points of `row` and without a disequality on a `selected` variable. No two
/// of them share a point, and none has a contradiction in its difference constraints.
pub(super) fn split_exclusions(row: Clause, selected: impl Fn(Var) -> bool) -> Result<Vec<Clause>> {
    let mut out = vec![];
    let mut pending = vec![row];
    while let Some(mut row) = pending.pop() {
        let open = |a: &Atom| a.1 == Test::Unequal && a.0.variables().any(&selected);
        let Some(i) = row.iter().position(open) else {
            out.push(row);
            continue;
        };
        let expr = row.remove(i).0;
        if excludes_zero(&row, &expr) {
            pending.push(row);
            continue;
        }
        check_size(out.len() + pending.len() + 1, 2)?;
        crate::runtime::expansion(2 * row.len())?;
        for side in [-expr.clone(), expr] {
            let strict = Atom::ge(side - Affine::constant(1));
            let part = simplify(row.iter().cloned().chain([strict]).collect());
            pending.extend(part.filter(|part| intersects(part, &[]) != Some(false)));
        }
    }
    Ok(out)
}

/// `row` with the opposite sign for each `selected` variable.
pub(super) fn mirror(row: &[Atom], selected: impl Fn(Var) -> bool) -> Clause {
    let sign = |x: Var| if selected(x) { -Affine::variable(x) } else { Affine::variable(x) };
    row.iter().map(|Atom(f, test)| Atom(f.replace(&sign), test.clone())).collect()
}

/// `row` with each axis on its own lattice, and each old axis in the new ones up to itself. The
/// change keeps the lexicographic order. `None`: the clause is empty.
pub(super) fn coordinates(mut row: Clause, axes: &[Var]) -> Option<(Clause, Vec<Affine>)> {
    let mut restore: Vec<_> = axes.iter().map(|&x| Affine::variable(x)).collect();
    for (i, &x) in axes.iter().enumerate().rev() {
        let (new, substitution) = super::envelope::rescale(&row, x)?;
        if let Some(expr) = substitution
            && expr.variables().all(|v| !v.is_local() && !axes[i + 1..].contains(&v))
        {
            for original in &mut restore[i..] {
                *original =
                    original.replace(&|v| if v == x { expr.clone() } else { Affine::variable(v) });
            }
            row = new.into_owned();
        }
    }
    Some((row, restore))
}

/// The minimum of the first `outputs` decisions of `row` in order, for all values of its other
/// variables. Each region has tests on these variables and on floors of them, which are its
/// locals, and the value of each output before the first one without a least value,
/// or no values for unbounded tuples when `keep_prefix` is false. The regions
/// use the bounds of `context` and do not repeat them. No disequality of `row` has a decision.
pub(super) fn regions(
    row: &[Atom],
    context: &[Atom],
    decisions: &[Var],
    outputs: usize,
    keep_prefix: bool,
) -> Result<Vec<(Clause, Vec<Affine>)>> {
    let symbols: Vec<Var> = columns(row).into_iter().filter(|x| !decisions.contains(x)).collect();
    let mut bounds = Clause::new();
    for Atom(f, test) in context {
        if !matches!(test, Test::Nonnegative | Test::Equal)
            || f.variables().any(|x| symbols.binary_search(&x).is_err())
        {
            continue;
        }
        bounds.push(Atom::ge(f.clone()));
        if *test == Test::Equal {
            bounds.push(Atom::ge(-f.clone()));
        }
    }
    let Some(bounds) = simplify(bounds) else { return Ok(vec![]) };
    let vars = [symbols.as_slice(), decisions].concat();
    let poly = lower(&row.iter().chain(&bounds).cloned().collect(), &vars)?.pop().unwrap();
    let hidden = poly.dimension() - symbols.len();
    let found = parametric_minimum(poly.rows(), symbols.len(), hidden, outputs, keep_prefix)?;
    let form =
        |r: &Vec<Int>| Affine::from_row(r, symbols.iter().copied().chain((0..).map(Var::Local)));
    let regions = found.into_iter().filter_map(|region| {
        let mut guard = simplify(region.guard.iter().map(|r| Atom::ge(form(r))).collect())?;
        guard.retain(|a| !implies(&bounds, std::slice::from_ref(a)));
        Some((guard, region.values.iter().map(form).collect()))
    });
    Ok(regions.collect())
}
