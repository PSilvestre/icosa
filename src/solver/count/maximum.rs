//! Certified maxima of guarded integer-valued polynomials.
mod critical;
mod quasi;

use super::products::connect;
use super::{Affine, Error, Formula, Int, MAX_SCAN, Polynomial, Result, region};
use crate::name::{Assignment, Var};
use crate::runtime::Traversal;
use crate::solver::{Atom, Bounds, Clause, components, next_index, temporary_index};
use num_integer::Integer;
use num_traits::{One, Signed, Zero};
use quasi::feasible;
use std::collections::{BTreeMap, BTreeSet};

// The integers from zero to below the limit.
fn below(limit: &Int) -> impl Iterator<Item = Int> {
    (0usize..).map(Int::from).take_while(move |i| i < limit)
}

// The arguments in 1..=last where the test h > 0 changes, for h(k) = Σ h[j]·C(k, j).
// The changes for its forward difference split 0..=last into monotone runs of h.
fn turns(h: &[Int], last: &Int, visits: &mut Traversal) -> Result<Vec<Int>> {
    if h.len() < 2 || !last.is_positive() {
        return Ok(Vec::new());
    }
    let mut ends = turns(&h[1..], &(last - 1), visits)?;
    ends.push(last.clone());
    let mut positive = |k: &Int| -> Result<bool> {
        visits.add(h.len())?;
        let (mut sum, mut binomial) = (h[0].clone(), Int::one());
        for (j, c) in h.iter().enumerate().skip(1) {
            binomial = binomial * (k + 1 - j) / j;
            sum += c * &binomial;
        }
        Ok(sum.is_positive())
    };
    let mut start = Int::ZERO;
    let mut sign = positive(&start)?;
    let mut cuts = Vec::new();
    for end in ends {
        if positive(&end)? != sign {
            let (mut before, mut after) = (start, end.clone());
            while &after - &before > Int::one() {
                let middle = (&before + &after).div_floor(&Int::from(2));
                if positive(&middle)? == sign {
                    before = middle;
                } else {
                    after = middle;
                }
            }
            cuts.push(after);
            sign = !sign;
        }
        start = end;
    }
    Ok(cuts)
}

impl Polynomial {
    // Lift each distinct floor to a uniquely determined integer quotient, a new temporary.
    // This retains the relation between an axis and its large-period floors.
    fn lift(&self, guard: &Formula) -> Result<(Self, Formula)> {
        let factors = self.terms().flat_map(|(_, args)| args).flat_map(|(f, _)| f.variables());
        let mut next = next_index(guard.variables().chain(factors), temporary_index);
        let mut floors = BTreeMap::new();
        let mut constraints = Vec::new();
        let mut out = Self::default();
        for (c, terms) in self.terms() {
            let mut product = Self::monomial(Vec::new(), c.clone());
            for factor in terms {
                // A slope of -1 stored as d-1 would give a face with d-1 residues.
                // Extract the integral part before choosing an elimination order.
                let (mut value, residual) = crate::solver::definitions::reduced_floor(factor);
                if let Some((sign, key)) = residual {
                    let quotient = floors.entry(key.clone()).or_insert_with(|| {
                        let (numerator, d) = key;
                        let q = Affine::variable(Var::Temporary(next));
                        next += 1;
                        constraints
                            .extend(Atom::remainder_bounds(numerator - q.clone() * d.clone(), d));
                        q
                    });
                    value = value + quotient.clone() * sign;
                }
                product = product.product(&Self::floor(value, &Int::one()))?;
            }
            out = out.add(product)?;
        }
        Ok((out, guard.and(&Formula::all(constraints))?))
    }

    // Along nested nonnegative fibers the extremal parameter wins.
    // On an infinite tail, one feasible residue recurs arbitrarily far.
    // A nonconstant polynomial on it must diverge. A constant on it
    // bounds all intervening residues by monotonicity.
    pub(crate) fn nested_maximum(&self, guard: &Formula, x: Var, up: bool) -> Result<Int> {
        let bounds = feasible(guard.image_bounds(&Affine::variable(x))?)?;
        if let Some(endpoint) = if up { bounds.max } else { bounds.min } {
            return Ok(self.evaluate_at(&Assignment::from([(x, endpoint)]))?.to_integer());
        }
        let mut point = feasible(guard.sample()?)?;
        let step = self.terms().flat_map(|(_, args)| args).fold(Int::one(), |n, (_, d)| n.lcm(d));
        let start = point.entry(x).or_default().clone();
        let tail = Affine::constant(start) + Affine::variable(x) * step;
        if self.replace(x, &tail)?.terms().any(|(_, args)| !args.is_empty()) {
            return Err(Error::Unbounded);
        }
        Ok(self.evaluate_at(&point)?.to_integer())
    }

    pub(crate) fn maximum(&self, guard: &Formula) -> Result<Int> {
        region()?;
        let linear = self.terms().all(|(_, args)| args.len() <= 1);
        let mut axes = BTreeSet::new();
        let mut period = Int::one();
        for (f, d) in self.terms().flat_map(|(_, args)| args) {
            axes.extend(f.variables());
            period = period.lcm(d);
        }
        // Evaluating a short parameter progression directly avoids
        // expanding floors or introducing extra integer variables.
        if let [row] = guard.clauses()
            && let Some(x) = axes.first().copied()
            && axes.len() == 1
            && let Some(test) = guard.univariate_test(x)
            && let Some((len, lo, step)) = super::fixed::short_range(row, x)
        {
            let mut best = None;
            for k in 0..len {
                region()?;
                let value = &lo + &step * k;
                if test(&value) {
                    let values = Assignment::from([(x, value)]);
                    best = best.max(Some(self.evaluate_at(&values)?.to_integer()));
                }
            }
            return feasible(best);
        }
        if (linear || axes.len() == 1)
            && let Some((x, step)) = self.coupled(linear)
        {
            return self.residues(guard, x, &step);
        }
        if linear {
            return self.linear_max(guard);
        }
        if axes.len() != 1 || !period.is_one() {
            return self.multivariate(guard, &axes, period.is_one());
        }
        self.ordinary(guard, *axes.first().unwrap())
    }

    // Lifting relaxes each floor on its own, so floors sharing an axis
    // can keep a loose LP bound across a huge range. Pick a rounded axis
    // whose residues remove it from every floor. A single linear floor
    // lifts tightly enough. Each split removes one axis, so the product
    // of all candidate periods bounds the subproblems.
    fn coupled(&self, linear: bool) -> Option<(Var, Int)> {
        let floors: BTreeSet<_> =
            self.terms().flat_map(|(_, args)| args).filter(|(_, d)| !d.is_one()).collect();
        let mut rounded = BTreeMap::<Var, (Int, usize)>::new();
        for (f, d) in floors {
            for (x, a) in f.iter() {
                let (step, count) = rounded.entry(x).or_insert_with(|| (Int::one(), 0));
                *step = step.lcm(&(d / a.gcd(d)));
                *count += 1;
            }
        }
        rounded.retain(|_, (_, count)| !linear || *count > 1);
        let cycles = rounded.values().fold(Int::one(), |n, (step, _)| n * step);
        let (x, (step, _)) = rounded.into_iter().next()?;
        (cycles <= Int::from(16)).then_some((x, step))
    }

    // After x := step*x + i, every floor extracts x as an integral part.
    fn residues(&self, guard: &Formula, x: Var, step: &Int) -> Result<Int> {
        let values = below(step).map(|i| Affine::variable(x) * step.clone() + Affine::constant(i));
        self.substitutions(guard, x, values)
    }

    // The greatest maximum over the substitutions x := v with a feasible guard.
    fn substitutions(
        &self,
        guard: &Formula,
        x: Var,
        values: impl Iterator<Item = Affine>,
    ) -> Result<Int> {
        let mut best = None;
        for v in values {
            region()?;
            let g = guard.substitute(x, &v);
            if g.sample()?.is_some() {
                best = best.max(Some(self.replace(x, &v)?.maximum(&g)?));
            }
        }
        feasible(best)
    }

    // A product of nonnegative, nondecreasing floors is nondecreasing.
    // To certify unbounded growth, require every factor to be strictly
    // positive so a vanishing factor cannot mask an unbounded direction.
    fn increasing(&self, minimum: &Assignment, strict: bool) -> bool {
        self.terms().all(|(c, args)| {
            c.is_positive()
                && args.iter().all(|(f, d)| {
                    d.is_positive()
                        && f.iter().all(|(_, a)| !a.is_negative())
                        && f.evaluate_at(minimum)
                            .is_ok_and(|n| if strict { n >= *d } else { !n.is_negative() })
                })
        })
    }

    fn multivariate(&self, guard: &Formula, axes: &BTreeSet<Var>, ordinary: bool) -> Result<Int> {
        let mut minimum = Assignment::new();
        let mut maximum = Assignment::new();
        for &x in axes {
            let bounds = feasible(guard.linear_bounds(&Affine::variable(x))?)?;
            minimum.extend(bounds.min.map(|a| (x, a)));
            maximum.extend(bounds.max.map(|b| (x, b)));
        }
        let widths = minimum.iter().filter_map(|(&x, a)| Some((maximum.get(&x)? - a, x, a)));
        let split = widths.min();
        if minimum.len() == axes.len() && self.increasing(&minimum, maximum.len() < axes.len()) {
            if maximum.len() < axes.len() {
                return Err(Error::Unbounded);
            }
            let corner = maximum
                .iter()
                .map(|(&x, v)| Atom::eq(Affine::variable(x) - Affine::constant(v.clone())));
            if guard.and(&Formula::all(corner))?.sample()?.is_some() {
                return Ok(self.evaluate_at(&maximum)?.to_integer());
            }
        }
        if !ordinary && split.as_ref().is_none_or(|s| s.0 >= Int::from(16)) {
            let (p, domain) = self.lift(guard)?;
            return p.maximum(&domain);
        }
        if ordinary
            && minimum.len() == axes.len()
            && let Some(value) = self.balanced(guard, &minimum)?
        {
            return Ok(value);
        }
        if ordinary && let Some(value) = self.critical(guard, axes, split.as_ref().map(|s| &s.0))? {
            return Ok(value);
        }
        let Some((width, x, lo)) = split.filter(|(width, ..)| *width < Int::from(MAX_SCAN)) else {
            return Err(Error::Unsupported("multivariate polynomial growth"));
        };
        let count = width + 1;
        self.substitutions(guard, x, below(&count).map(|i| Affine::constant(lo + i)))
    }

    fn critical(
        &self,
        guard: &Formula,
        axes: &BTreeSet<Var>,
        width: Option<&Int>,
    ) -> Result<Option<Int>> {
        let [row] = guard.clauses() else { return Ok(None) };
        let mut plan = None;
        let mut cost = width.map(|w| w + 1);
        for &x in axes {
            let candidates = self.candidates(row, x)?;
            let size: Int = candidates.iter().map(|(_, d)| d).sum();
            if !size.is_zero() && cost.as_ref().is_none_or(|limit| &size < limit) {
                cost = Some(size);
                plan = Some((x, candidates));
            }
        }
        let Some((x, candidates)) = plan else {
            return self.independent(row, axes);
        };
        if cost.is_some_and(|c| c > Int::from(MAX_SCAN))
            && let Some(value) = self.peak(guard, axes)?
        {
            return Ok(Some(value));
        }
        let mut best = None;
        for (f, d) in candidates {
            for i in below(&d) {
                if let Some((value, domain)) =
                    self.on_face(row, x, &(f.clone() - Affine::constant(i)), &d)?
                {
                    best = best.max(Some(value.maximum(&domain)?));
                }
            }
        }
        Ok(best)
    }

    // On a Cartesian product each additive component attains its maximum
    // independently. Include guard-only variables so indirect links count.
    fn independent(&self, row: &Clause, axes: &BTreeSet<Var>) -> Result<Option<Int>> {
        if axes.len() < 2 {
            return Ok(None);
        }
        let mut names = axes.clone();
        names.extend(row.iter().flat_map(|atom| atom.0.variables()));
        let ids: BTreeMap<_, _> = names.into_iter().zip(0..).collect();
        let guards = row.iter().flat_map(|atom| connect(atom.0.variables()));
        let terms = self
            .terms()
            .flat_map(|(_, factors)| connect(factors.iter().flat_map(|(f, _)| f.variables())));
        let edges = guards.chain(terms).map(|(x, y)| (ids[&x], ids[&y]));
        let groups = components(ids.len(), edges);
        let group = |v: Var| groups[ids[&v]];
        let first = *axes.first().unwrap();
        if axes.iter().all(|&x| group(x) == group(first)) {
            return Ok(None);
        }

        // Keep every subproblem integer-valued even for rational coefficients.
        let scale = self.coefficient_scale();
        let mut parts = BTreeMap::<usize, (Self, Clause)>::new();
        for (c, factors) in self.terms() {
            let x = factors.iter().flat_map(|(f, _)| f.variables()).next().unwrap_or(first);
            parts.entry(group(x)).or_default().0.insert(factors.to_vec(), c * &scale);
        }
        for atom in row {
            let x = atom.0.variables().next().unwrap_or(first);
            if let Some((_, guard)) = parts.get_mut(&group(x)) {
                guard.push(atom.clone());
            }
        }
        let mut total = Int::ZERO;
        for (part, guard) in parts.into_values() {
            total += part.maximum(&Formula(vec![guard]))?;
        }
        debug_assert!(total.is_multiple_of(&scale));
        Ok(Some(total / scale))
    }

    // Each sign change of the forward difference ends a monotone run. The greatest value lies
    // at an end of the guard in one run, so the cost grows with the bits of the range.
    fn ordinary(&self, guard: &Formula, x: Var) -> Result<Int> {
        let axis = Affine::variable(x);
        let mut domain = guard.clone();
        let mut bounds = feasible(domain.linear_bounds(&axis)?)?;
        if bounds.min.is_none() || bounds.max.is_none() {
            domain = self.truncate(guard, x, &bounds)?;
            bounds = feasible(domain.linear_bounds(&axis)?)?;
        }
        let (lo, hi) = bounds.min.zip(bounds.max).expect("a truncated domain");
        let value = |v: Int| self.evaluate_at(&Assignment::from([(x, v)]));
        let scale = self.coefficient_scale();
        let degree = self.terms().map(|(_, args)| args.len()).max().unwrap_or_default();
        let mut values = (0..=degree)
            .map(|i| -> Result<Int> { Ok((value(&lo + i)? * &scale).to_integer()) })
            .collect::<Result<Vec<_>>>()?;
        let mut steps = Vec::with_capacity(degree);
        while values.len() > 1 {
            values = values.windows(2).map(|w| &w[1] - &w[0]).collect();
            steps.push(values[0].clone());
        }
        let length = hi - &lo;
        let mut ends = vec![Int::ZERO];
        ends.extend(turns(&steps, &(&length - 1), &mut Traversal::default())?);
        ends.push(length);
        let mut best = None;
        for run in ends.windows(2) {
            region()?;
            let run = Formula::all([
                Atom::ge(axis.clone() - Affine::constant(&lo + &run[0])),
                Atom::ge(Affine::constant(&lo + &run[1]) - axis.clone()),
            ]);
            let Some(reached) = domain.and(&run)?.linear_bounds(&axis)? else { continue };
            for v in reached.min.into_iter().chain(reached.max) {
                best = best.max(Some(value(v)?.to_integer()));
            }
        }
        feasible(best)
    }

    // An improving point on a decreasing infinite tail must occur
    // inside the Cauchy root bound of p(t) - p(witness).
    fn truncate(&self, g: &Formula, x: Var, b: &Bounds) -> Result<Formula> {
        let (lead, args) = self.terms().max_by_key(|(_, args)| args.len()).unwrap();
        if (b.max.is_none() && lead.is_positive())
            || (b.min.is_none() && lead.is_positive() == args.len().is_even())
        {
            return Err(Error::Unbounded);
        }
        let mut witness = feasible(g.sample()?)?;
        witness.entry(x).or_default();
        let constant = self.evaluate_at(&witness)?.abs();
        let largest = self.terms().map(|(c, _)| c.abs()).max().unwrap();
        let radius = ((largest + constant) / lead.abs()).ceil().to_integer() + Int::one();
        let axis = Affine::variable(x);
        let bound = Affine::constant(radius);
        g.and(&Formula::all([Atom::ge(bound.clone() - axis.clone()), Atom::ge(bound + axis)]))
    }
}
