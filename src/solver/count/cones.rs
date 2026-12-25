//! Weighted sums over rational trapezoids in two dimensions. Replace a
//! long residue table by a signed fan of unimodular dual cones.
use super::{Affine, Int, Polynomial, Result, polynomial::Factor, region};
use crate::name::Var;
use crate::{Rational, solver::check_size};
use num_integer::Integer;
use num_traits::{One, Signed, Zero};

type Pair = (Int, Int);

fn factorial(n: usize) -> Int {
    (1..=n).fold(Int::one(), |x, k| x * k)
}

// Coefficients of z exp(A z)/(exp(z)-1). All operations stay symbolic
// in A, the integer ceiling of one facet evaluated at the vertex.
fn bernoulli(a: &Polynomial, n: usize) -> Result<Vec<Polynomial>> {
    let mut power = Polynomial::weight(&[]);
    let mut result = vec![power.clone()];
    for k in 1..=n {
        power = power.product(a)?.scaled(&Rational::new(Int::one(), k.into()));
        let mut term = power.clone();
        for (i, p) in result.iter().enumerate() {
            term = term.add(p.clone().scaled(&Rational::new(-Int::one(), factorial(k + 1 - i))))?;
        }
        result.push(term);
    }
    Ok(result)
}

// Read [t^q] g(t)^(i-1) h(t)^(n+1-i) by formal division. Extracting
// moments after the signed sum is valid because the poles cancel there.
fn coefficient(g: &Pair, h: &Pair, degree: usize, power: usize, order: usize) -> Rational {
    let mut series = vec![Rational::one()];
    for j in 0..degree + 2 {
        let (constant, slope) = if j < power { g } else { h };
        series.push(Rational::zero());
        for k in (1..series.len()).rev() {
            series[k] = &series[k] * constant + &series[k - 1] * slope;
        }
        series[0] *= constant;
    }
    for (constant, slope) in [g, h] {
        if constant.is_zero() {
            series.remove(0);
            for c in &mut series {
                *c /= slope;
            }
        } else {
            series[0] /= constant;
            for k in 1..series.len() {
                series[k] = (&series[k] - &series[k - 1] * slope) / constant;
            }
        }
    }
    series[order].clone()
}

struct Vertex {
    x: Affine,
    y: Affine,
    d: Int,
}

impl Vertex {
    fn ceiling(&self, u: &Pair) -> Polynomial {
        let n = self.x.clone() * u.0.clone() + self.y.clone() * u.1.clone();
        Polynomial::floor(n + Affine::constant(&self.d - 1), &self.d)
    }

    // The inverse of the two primitive normals gives the lattice rays.
    // At substitution (z,t*z), [z^(p+q)t^q] times p!q! gives sum x^p y^q.
    fn cone(&self, u: &Pair, v: &Pair, px: usize, py: usize) -> Result<Polynomial> {
        let det = &u.0 * &v.1 - &u.1 * &v.0;
        debug_assert!(det.abs().is_one());
        let left = (&v.1 * &det, -&v.0 * &det);
        let right = (-&u.1 * &det, &u.0 * &det);
        let degree = px + py;
        let first = bernoulli(&self.ceiling(u), degree + 2)?;
        let second = bernoulli(&self.ceiling(v), degree + 2)?;
        let mut out = Polynomial::default();
        for (i, (x, y)) in first.iter().zip(second.iter().rev()).enumerate() {
            let coefficient_t = coefficient(&left, &right, degree, i, py);
            if !coefficient_t.is_zero() {
                out = out.add(x.product(y)?.scaled(&coefficient_t))?;
            }
        }
        Ok(out.scaled(&Rational::from_integer(det * factorial(px) * factorial(py))))
    }
}

// x >= cut and y >= (a*x+b)/m. Subdivide in the dual: shared rays
// dualize to cones containing lines, whose generating functions vanish.
// Nearest quotients halve the remainder even for almost parallel rays.
fn wedge(cut: &Factor, line: &Factor, x: Var, powers: (usize, usize)) -> Result<Polynomial> {
    let (limit, scale) = cut;
    let (expr, modulus) = line;
    let (slope, offset) = expr.split(x);
    let vertex = Vertex {
        x: limit.clone() * modulus.clone(),
        y: limit.clone() * slope.clone() + offset * scale.clone(),
        d: scale * modulus,
    };
    let mut u = (Int::one(), Int::zero());
    let mut v = (Int::zero(), Int::one());
    let (mut numerator, mut denominator) = (-slope, modulus.clone());
    let mut sum = Polynomial::default();
    while !denominator.is_zero() {
        region()?;
        let quotient = (&numerator + (&denominator >> 1usize)).div_floor(&denominator);
        let remainder = numerator - &quotient * &denominator;
        let w = (&v.0 + &quotient * &u.0, &v.1 + quotient * &u.1);
        sum = sum.add(vertex.cone(&u, &w, powers.0, powers.1)?)?;
        v = if remainder.is_negative() { (-u.0, -u.1) } else { u };
        u = w;
        (numerator, denominator) = (denominator, remainder.abs());
    }
    Ok(sum)
}

// Sum x^p F(x)^q, where F is a single floor. Telescope F^q as the
// signed sum of (y+1)^q-y^q over 0 <= y < F. This also works for F < 0.
fn trapezoid(x: Var, floor: &Factor, cuts: [&Factor; 2], p: usize, q: usize) -> Result<Polynomial> {
    let zero = (Affine::default(), Int::one());
    let top = (floor.0.clone() + Affine::constant(Int::one() - &floor.1), floor.1.clone());
    let mut sum = Polynomial::default();
    for j in 0..q {
        let mut term = Polynomial::default();
        for (cut, line, sign) in
            [(cuts[0], &zero, 1), (cuts[0], &top, -1), (cuts[1], &zero, -1), (cuts[1], &top, 1)]
        {
            let poly = wedge(cut, line, x, (p, j))?;
            term = term.add(if sign > 0 { poly } else { poly.negate() })?;
        }
        sum =
            sum.add(term.scaled(&Rational::new(factorial(q), factorial(j) * factorial(q - j))))?;
    }
    Ok(sum)
}

impl Polynomial {
    pub(super) fn simple_floors(&self, x: Var, stride: &Int) -> bool {
        self.terms().all(|(_, args)| {
            let mut floors = args
                .iter()
                .filter(|(f, d)| f.coefficient(x).is_some_and(|a| !(a * stride).is_multiple_of(d)));
            let first = floors.next();
            floors.all(|f| Some(f) == first)
        })
    }
}

pub(super) fn sum_floors(
    weight: &Polynomial,
    x: Var,
    lo: &Factor,
    hi: &Factor,
) -> Result<Polynomial> {
    let end = (hi.0.clone() + Affine::constant(1), hi.1.clone());
    let mut plain = Polynomial::default();
    let mut sum = Polynomial::default();
    for (c, args) in weight.terms() {
        let Some(floor) = args.iter().find(|(f, d)| !d.is_one() && f.contains(x)) else {
            plain.insert(args.to_vec(), c.clone());
            continue;
        };
        let q = args.iter().filter(|&f| f == floor).count();
        let rest: Vec<_> = args.iter().filter(|(f, _)| !f.contains(x)).cloned().collect();
        let p = args.len() - rest.len() - q;
        check_size(p + q + 2, p + q + 2)?;
        let value = trapezoid(x, floor, [lo, &end], p, q)?;
        sum = sum.add(Polynomial::monomial(rest, c.clone()).product(&value)?)?;
    }
    sum.add(plain.integrate(x, &Affine::default(), &Int::one(), lo, hi)?)
}
