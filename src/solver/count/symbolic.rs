//! Eliminate one lattice coordinate at a time, partitioning parameter
//! space where the active lower or upper bound changes.
use super::{
    Affine, Cap, Clause, Error, Formula, Int, Output, Polynomial, Proof, Result, Test, partition,
    polynomial::Factor, progression, race, region,
};
use crate::name::Var;
use crate::solver::{Atom, difference, envelope::sides, implies};
use num_integer::Integer;
use num_traits::{One, Signed, ToPrimitive};
use std::collections::{BTreeMap, BTreeSet};

pub(super) fn period(weight: &Polynomial, x: Var, stride: &Int) -> Int {
    weight.terms().flat_map(|(_, args)| args).fold(stride.clone(), |p, (f, d)| {
        if let Some(a) = f.coefficient(x) { p.lcm(&(d / a.gcd(d))) } else { p }
    })
}

// The first bound attaining an extreme owns ties. Compare the rational
// endpoints before rounding so every chamber guard stays affine.
fn active(bounds: &[Factor], index: usize, lower: bool) -> impl Iterator<Item = Atom> + '_ {
    let (a, d) = &bounds[index];
    bounds.iter().enumerate().map(move |(i, (b, e))| {
        let diff = a.clone() * e.clone() - b.clone() * d.clone();
        let margin = if lower { diff } else { -diff };
        Atom::ge(margin - Affine::constant(i32::from(i < index)))
    })
}

// The last axis `x` is summed first, then the `outer` ones.
struct Slice<'a> {
    x: Var,
    outer: &'a [Var],
    axes: &'a [Var],
    weight: &'a Polynomial,
    out: &'a mut Output,
}

impl Slice<'_> {
    fn process(&mut self, row: &Clause) -> Result<()> {
        if let Some((rest, holes)) = super::holes(row, self.x) {
            integrate(&Formula::all(rest.clone()), self.axes, self.weight, self.out)?;
            let negative = self.weight.clone().negate();
            for hole in holes {
                crate::runtime::check()?;
                let part = Formula::all(rest.iter().cloned().chain([hole]));
                integrate(&part, self.axes, &negative, self.out)?;
            }
            return Ok(());
        }
        let Some((start, stride)) = progression(row, self.x) else { return Ok(()) };
        for (i, atom) in row.iter().enumerate() {
            if let Test::Divisible(d, true) = &atom.1
                && let Some(a) = atom.0.coefficient(self.x)
                && !(a * &stride).is_multiple_of(d)
            {
                return self.reparameterize(row, i, d);
            }
        }
        let step = period(self.weight, self.x, &stride);
        // Residue work grows with the period. A Euclidean split takes
        // logarithmically many steps on the two endpoint wedges.
        let width = &step / &stride;
        let cones =
            width > Int::from(width.bits()) * 2 && self.weight.simple_floors(self.x, &stride);
        let step = if cones { &stride } else { &step };
        let width = (step / &stride).to_usize().ok_or(Error::cap(Cap::CountingResidues))?;
        for i in 0..width {
            region()?;
            let origin = start.clone() + Affine::constant(&stride * i);
            self.residue(row, &origin, step, cones)?;
        }
        Ok(())
    }

    // a*x+b = 0 (mod d) needs g=gcd(a,d) to divide b. If progression
    // cannot divide b symbolically, retain that guard on the other axes.
    // Bezout gives the bijection x = (d*t - inverse*b)/g.
    fn reparameterize(&mut self, row: &Clause, index: usize, d: &Int) -> Result<()> {
        let (a, b) = row[index].0.split(self.x);
        let eg = a.extended_gcd(d);
        let numerator = Affine::variable(self.x) * d.clone() - b.clone() * eg.x;
        let mut reduced = row.clone();
        reduced.remove(index);
        let domain = Formula::all(
            reduced
                .iter()
                .map(|a| a.substitute(self.x, &numerator, &eg.gcd))
                .chain([Atom(b, Test::Divisible(eg.gcd.clone(), true))]),
        );
        let weight = self.weight.substitute(self.x, &numerator, &eg.gcd)?;
        integrate(&domain, self.axes, &weight, self.out)
    }

    fn residue(&mut self, row: &Clause, start: &Affine, step: &Int, cones: bool) -> Result<()> {
        let value = start.clone() + Affine::variable(self.x) * step.clone();
        let atoms = row.iter().map(|a| {
            let mut b = a.substitute(self.x, &value, &Int::one());
            // step is a common period, so only the residue matters.
            if matches!(b.1, Test::Divisible(..)) {
                b.0.remove(self.x);
            }
            b
        });
        let f = Formula::all(atoms);
        let Some(clause) = f.0.first() else { return Ok(()) };
        let (lower, upper, independent) = sides(clause, self.x);
        if lower.is_empty() || upper.is_empty() {
            if f.sample()?.is_some() {
                return Err(Error::Unbounded);
            }
            return Ok(());
        }
        for (i, lo) in lower.iter().enumerate() {
            for (j, hi) in upper.iter().enumerate() {
                region()?;
                let nonempty = Atom::ge(hi.0.clone() * lo.1.clone() - lo.0.clone() * hi.1.clone());
                let chamber = Formula::all(
                    independent
                        .iter()
                        .cloned()
                        .chain(active(&lower, i, true))
                        .chain(active(&upper, j, false))
                        .chain([nonempty]),
                );
                if chamber.0.is_empty() {
                    continue;
                }
                let sum = if cones {
                    super::cones::sum_floors(&self.weight.replace(self.x, &value)?, self.x, lo, hi)?
                } else {
                    self.weight.integrate(self.x, start, step, lo, hi)?
                };
                integrate(&chamber, self.outer, &sum, self.out)?;
            }
        }
        Ok(())
    }
}

// The most vertices of a polyhedron with this many rows and coordinates.
fn bases(rows: usize, n: usize) -> usize {
    (1..=n.min(rows - n)).fold(1usize, |v, k| v.saturating_mul(rows + 1 - k) / k)
}

// Whether the largest coupled period exceeds the number of bases. A common factor of the
// coefficients rounds only the parameter offset, so the primitive normal gives the period.
fn long_period(row: &Clause, axes: &[Var], bases: usize) -> bool {
    row.iter().any(|Atom(f, test)| {
        let coefficients: Vec<Int> =
            axes.iter().filter_map(|&x| f.coefficient(x)).map(Signed::abs).collect();
        if coefficients.len() < 2 {
            return false;
        }
        let period = if let Test::Divisible(d, _) = test {
            d.clone()
        } else {
            let gcd = coefficients.iter().fold(Int::ZERO, |g, c| g.gcd(c));
            coefficients.into_iter().max().unwrap_or_default() / gcd
        };
        period > Int::from(bases)
    })
}

// A single-valued weight may mention otherwise independent blocks.
// Substitute its output before using the equality to rewrite an input.
fn pivot(row: &Clause, axes: &[Var]) -> Option<usize> {
    row.iter()
        .filter(|a| a.1 == Test::Equal)
        .flat_map(|a| {
            axes.iter().enumerate().filter_map(move |(i, &x)| {
                a.0.coefficient(x)
                    .map(|c| (c.abs(), !matches!(x, Var::Output(_)), a.0.terms().len(), i))
            })
        })
        .min()
        .map(|(_, _, _, i)| i)
}

// For one affine form and a common guard, all residues lie in a class
// modulo the gcd of their periods and differences. A period m covers
// that class exactly when it supplies all m/gcd distinct residues.
fn residue_union(rows: &[Clause]) -> Result<Option<Formula>> {
    let first = &rows[0];
    let Some((i, Atom(base, Test::Divisible(period, true)))) =
        first.iter().enumerate().find(|(_, a)| matches!(a.1, Test::Divisible(_, true)))
    else {
        return Ok(None);
    };
    let mut step = period.clone();
    let mut classes = BTreeMap::<&Int, BTreeSet<Int>>::new();
    let mut visits = crate::runtime::Traversal::default();
    for row in rows {
        visits.step()?;
        let Some(Atom(form, Test::Divisible(d, true))) = row.get(i) else { return Ok(None) };
        if form.terms() != base.terms() || row[..i] != first[..i] || row[i + 1..] != first[i + 1..]
        {
            return Ok(None);
        }
        step = step.gcd(d).gcd(&(form.intercept() - base.intercept()));
        classes.entry(d).or_default().insert(form.intercept().mod_floor(d));
    }
    if classes.iter().any(|(d, values)| &step * values.len() == **d) {
        let mut merged = first.clone();
        merged[i].1 = Test::Divisible(step, true);
        return Ok(Some(Formula::all(merged)));
    }
    // At one period, different residues cannot overlap.
    Ok((classes.len() == 1 && classes[period].len() == rows.len()).then(|| Formula(rows.to_vec())))
}

// Every point must occur in a consecutive run of clauses. For each
// interior clause B, prove that any earlier point also in its successor
// satisfies B. Each test of B can follow from either side.
fn consecutive_order(rows: &[Clause]) -> Result<Option<Vec<&Clause>>> {
    if rows.len() < 3 {
        return Ok(None);
    }
    let mut visits = crate::runtime::Traversal::default();
    visits.add(rows.len())?;
    let mut order: Vec<_> = rows.iter().collect();
    order.sort_unstable();
    let mut common = order[0].clone();
    for pair in order[1..].windows(2) {
        let (middle, next) = (pair[0], pair[1]);
        let mut shared = Vec::new();
        for atom in middle {
            visits.add(common.len() + 1)?;
            let test = std::slice::from_ref(atom);
            if implies(&common, test) {
                shared.push(atom.clone());
            } else {
                visits.add(next.len())?;
                if !implies(next, test) {
                    return Ok(None);
                }
            }
        }
        common = shared;
    }
    Ok(Some(order))
}

fn integrate_union(
    rows: &[Clause],
    axes: &[Var],
    weight: &Polynomial,
    out: &mut Output,
) -> Result<()> {
    if let Some(disjoint) = residue_union(rows)? {
        crate::runtime::charge(crate::Work::Region, rows.len() - 1)?;
        for row in disjoint.0 {
            integrate(&Formula(vec![row]), axes, weight, out)?;
        }
        return Ok(());
    }

    // Assign every point to the first clause that contains it. A
    // disjoint split avoids the exponential inclusion-exclusion tree
    // for long unions of overlapping domains.
    let order = consecutive_order(rows)?;
    let mut seen = Vec::new();
    for (i, original) in rows.iter().enumerate() {
        let (row, overlaps) = match &order {
            Some(path) => (path[i], &path[i.saturating_sub(1)..i]),
            None => (original, seen.as_slice()),
        };
        let mut fresh = vec![row.clone()];
        for &prior in overlaps {
            let mut next = Vec::new();
            for fragment in fresh {
                region()?;
                next.extend(Formula::split_clause(fragment, prior)?.0);
            }
            fresh = next;
            if fresh.is_empty() {
                break;
            }
        }
        if order.is_none() && !fresh.is_empty() {
            seen.push(row);
        }
        for fragment in fresh {
            integrate(&Formula(vec![fragment]), axes, weight, out)?;
        }
    }
    Ok(())
}

// Separate bounds on every axis make each fiber finite. Summation then
// handles empty fibers without first solving for a point in the entire set.
fn bounded(row: &Clause, x: Var) -> bool {
    let (mut lower, mut upper) = (false, false);
    for Atom(f, test) in row {
        if *test == Test::Nonnegative
            && let Some(c) = f.coefficient(x)
            && f.variables().all(|y| y == x || matches!(y, Var::Parameter(_)))
        {
            lower |= c.is_positive();
            upper |= c.is_negative();
        }
    }
    lower && upper
}

pub(crate) fn integrate(
    f: &Formula,
    axes: &[Var],
    weight: &Polynomial,
    out: &mut Output,
) -> Result<()> {
    if (weight.empty() && axes.is_empty()) || f.0.is_empty() {
        return Ok(());
    }
    region()?;
    if axes.is_empty() {
        out.push((f.clone(), weight.clone()));
        return Ok(());
    }
    if f.0.len() > 1 {
        return integrate_union(&f.0, axes, weight, out);
    }
    let row = &f.0[0];
    if let Some(i) = pivot(row, axes) {
        let mut outer = axes.to_vec();
        let x = outer.remove(i);
        if let Some((reduced, r, scale)) = crate::solver::solve_equality(row, x)? {
            let value = weight.substitute(x, &-r, &scale)?;
            integrate(&Formula(vec![reduced]), &outer, &value, out)?;
        }
        return Ok(());
    }
    if difference::intersects(row, &[]) == Some(false)
        || (!axes.iter().all(|&x| bounded(row, x)) && f.sample()?.is_none())
        || super::products::integrate(row, axes, weight, out, |domain, vars, factor| {
            let mut terms = Vec::new();
            integrate(domain, vars, factor, &mut terms)?;
            Ok(partition(terms)?.0)
        })?
    {
        return Ok(());
    }
    if let Some((domain, value)) = super::congruences::reduce(row, axes, weight)? {
        return integrate(&domain, axes, &value, out);
    }
    let (&x, outer) = axes.split_last().expect("a counted axis");
    // Planar slices already have a direct Euclidean decomposition.
    if axes.len() < 3 || row.len() < axes.len() {
        return Slice { x, outer, axes, weight, out }.process(row);
    }
    let Some(moments) = super::brion::moments(axes, weight) else {
        return Slice { x, outer, axes, weight, out }.process(row);
    };
    // Slices cost the product of the periods, and vertex cones the number of bases.
    let slices = || -> Result<_> {
        let mut terms = Vec::new();
        Slice { x, outer, axes, weight, out: &mut terms }.process(row)?;
        Ok(Some(terms))
    };
    let cones = || -> Result<_> {
        let mut terms = Vec::new();
        super::brion::integrate(f, axes, &moments, &mut terms)?;
        Ok(Some(terms))
    };
    let bases = bases(row.len(), axes.len());
    let mut proofs = vec![Proof::new(1, slices), Proof::new(8, cones)];
    // Start with the proof that this estimate of the costs prefers.
    if long_period(row, axes, bases) {
        proofs.reverse();
    }
    out.append(&mut race(bases.saturating_mul(8), proofs)?);
    Ok(())
}
