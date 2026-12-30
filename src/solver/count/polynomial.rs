//! Sparse rational polynomials in integer floor expressions.
use super::{Affine, Int, Result};
use crate::name::{Assignment, Values, Var};
use crate::runtime::Traversal;
use crate::{Rational, polyhedron::lattice::add_term, solver::check_size};
use num_integer::Integer;
use num_traits::{One, Zero};
use std::collections::BTreeMap;
use std::sync::{Arc, OnceLock};

pub(super) type Factor = (Affine, Int);

// Divide by the variable gcd before retaining a floor. Only the
// constant needs rounding, including for negative offsets.
pub(super) fn reduced(mut f: Affine, d: &Int) -> Factor {
    let gcd = f.iter().fold(d.clone(), |g, (_, v)| g.gcd(v));
    if gcd.is_one() {
        return (f, d.clone());
    }
    f.divide_floor(&gcd);
    (f, d / gcd)
}

type Terms = BTreeMap<Vec<Factor>, Rational>;

#[derive(Debug)]
struct Product {
    factors: Vec<Polynomial>,
    expanded: OnceLock<Polynomial>,
}

#[derive(Clone, Debug)]
enum Form {
    Sparse(Terms),
    Product(Arc<Product>),
}

/// Sum of rational multiples of products of integer floor expressions.
#[derive(Clone, Debug)]
pub struct Polynomial(Form);

impl Default for Polynomial {
    fn default() -> Self {
        Self(Form::Sparse(Terms::new()))
    }
}

impl PartialEq for Polynomial {
    fn eq(&self, rhs: &Self) -> bool {
        self.sparse() == rhs.sparse()
    }
}
impl Eq for Polynomial {}

impl Polynomial {
    fn sparse(&self) -> &Terms {
        match &self.0 {
            Form::Sparse(terms) => terms,
            Form::Product(p) => p
                .expanded
                .get_or_init(|| p.factors.iter().fold(Self::weight(&[]), |a, b| a.multiply(b)))
                .sparse(),
        }
    }

    /// The terms, after the request pays for a product that has not been multiplied out.
    pub(super) fn expand(&self) -> Result<&Terms> {
        if let Form::Product(p) = &self.0
            && p.expanded.get().is_none()
        {
            let mut visits = Traversal::default();
            let mut size = 1usize;
            for f in &p.factors {
                size = size.saturating_mul(f.expand()?.len());
                visits.add(size)?;
            }
        }
        Ok(self.sparse())
    }

    fn into_terms(self) -> Result<Terms> {
        match self.0 {
            Form::Sparse(terms) => Ok(terms),
            Form::Product(_) => self.expand().cloned(),
        }
    }

    // Only completed sums are kept factored. Reserve the expansion bound
    // here because terms() is infallible. Combine like terms if necessary.
    pub(super) fn factored(mut factors: Vec<Self>) -> Result<Self> {
        if factors.iter().any(Self::empty) {
            return Ok(Self::default());
        }
        if factors.len() == 1 {
            return Ok(factors.pop().unwrap());
        }
        let mut size = 1;
        for f in &factors {
            let n = f.expand()?.len();
            if check_size(size, n).is_err() {
                return factors.iter().try_fold(Self::weight(&[]), |a, b| a.product(b));
            }
            size *= n;
        }
        Ok(Self(Form::Product(Arc::new(Product { factors, expanded: OnceLock::new() }))))
    }

    pub(super) fn is_product(&self) -> bool {
        matches!(self.0, Form::Product(_))
    }

    /// Each term is a coefficient times the product of floor(numerator / denominator).
    /// Repeated factors encode powers. An empty product equals one.
    pub fn terms(&self) -> impl Iterator<Item = (&Rational, &[(Affine, Int)])> {
        self.sparse().iter().map(|(powers, c)| (c, powers.as_slice()))
    }

    /// The value at parameter values.
    pub fn evaluate(&self, values: &Values) -> Result<Rational> {
        self.evaluate_by(&|f| f.evaluate(values))
    }

    pub(crate) fn evaluate_at(&self, point: &Assignment) -> Result<Rational> {
        self.evaluate_by(&|f| f.evaluate_at(point))
    }

    /// Preflight a rational operation using an upper bound on intermediate bit lengths.
    pub(crate) fn check_bits(bits: u64) -> Result<()> {
        if bits > 1_048_576 {
            return Err(crate::Error::cap(crate::Cap::ConstantSize));
        }
        crate::runtime::charge(
            crate::Work::Region,
            usize::try_from(bits.div_ceil(4096).max(1)).unwrap(),
        )
    }

    pub(crate) fn width(q: &Rational) -> u64 {
        q.numer().bits().max(q.denom().bits())
    }

    /// Evaluate a public expression leaf without expanding any factored product.
    pub(crate) fn checked_value(&self, point: &Assignment) -> Result<Rational> {
        if let Form::Product(p) = &self.0 {
            return p.factors.iter().try_fold(Rational::one(), |a, b| {
                let b = b.checked_value(point)?;
                Self::check_bits(Self::width(&a) + Self::width(&b))?;
                Ok(a * b)
            });
        }
        let mut sum = Rational::zero();
        for (coefficient, factors) in self.terms() {
            Self::check_bits(Self::width(coefficient))?;
            let mut term = coefficient.clone();
            for (f, d) in factors {
                Self::check_bits(f.intercept().bits().max(d.bits()))?;
                let mut value = f.intercept().clone();
                for (x, a) in f.iter() {
                    let v = point.get(&x).ok_or_else(|| crate::Error::Missing(x.to_string()))?;
                    Self::check_bits(value.bits().max(v.bits() + a.bits()) + 1)?;
                    value += v * a;
                }
                Self::check_bits(Self::width(&term) + value.bits())?;
                term *= value.div_floor(d);
            }
            Self::check_bits(Self::width(&sum) + Self::width(&term) + 1)?;
            sum += term;
        }
        Ok(sum)
    }

    fn evaluate_by(&self, value: &impl Fn(&Affine) -> Result<Int>) -> Result<Rational> {
        if let Form::Product(p) = &self.0 {
            return p
                .factors
                .iter()
                .try_fold(Rational::one(), |a, b| Ok(a * b.evaluate_by(value)?));
        }
        let mut sum = Rational::zero();
        for (coefficient, factors) in self.terms() {
            let mut term = coefficient.clone();
            for (f, d) in factors {
                term *= value(f)?.div_floor(d);
            }
            sum += term;
        }
        Ok(sum)
    }

    pub(super) fn coefficient_scale(&self) -> Int {
        self.terms().fold(Int::one(), |d, (c, _)| d.lcm(c.denom()))
    }

    /// The least multiple of `stride` that is a whole period in `x` of every floor.
    pub(super) fn period(&self, x: Var, stride: &Int) -> Int {
        self.terms().flat_map(|(_, args)| args).fold(stride.clone(), |p, (f, d)| {
            if let Some(a) = f.coefficient(x) { p.lcm(&(d / a.gcd(d))) } else { p }
        })
    }

    pub(super) fn weight(product: &[Var]) -> Self {
        let powers = product.iter().map(|&x| (Affine::variable(x), Int::one())).collect();
        Self::monomial(powers, Rational::one())
    }

    pub(crate) fn monomial(factors: Vec<Factor>, c: Rational) -> Self {
        let mut result = Self::default();
        result.insert(factors, c);
        result
    }

    pub(crate) fn empty(&self) -> bool {
        matches!(&self.0, Form::Sparse(terms) if terms.is_empty())
    }

    pub(super) fn insert(&mut self, mut factors: Vec<Factor>, c: Rational) {
        if c.is_zero() {
            return;
        }
        let Form::Sparse(terms) = &mut self.0 else {
            unreachable!("a completed product gains no term")
        };
        factors.sort_unstable();
        add_term(terms, factors, c);
    }

    pub(super) fn add(self, rhs: Self) -> Result<Self> {
        if self.empty() {
            return Ok(rhs);
        }
        if rhs.empty() {
            return Ok(self);
        }
        let (mut terms, rhs) = (self.into_terms()?, rhs.into_terms()?);
        Traversal::default().add(rhs.len())?;
        for (factors, c) in rhs {
            add_term(&mut terms, factors, c);
        }
        Ok(Self(Form::Sparse(terms)))
    }

    pub(super) fn negate(self) -> Self {
        self.scaled(&-Rational::one())
    }

    pub(super) fn scaled(self, factor: &Rational) -> Self {
        if factor.is_zero() {
            return Self::default();
        }
        Self(match self.0 {
            Form::Sparse(mut terms) => {
                for c in terms.values_mut() {
                    *c *= factor;
                }
                Form::Sparse(terms)
            }
            // One factor takes the scale, so the product stays factored.
            Form::Product(p) => {
                let mut factors = p.factors.clone();
                factors[0] = std::mem::take(&mut factors[0]).scaled(factor);
                Form::Product(Arc::new(Product { factors, expanded: OnceLock::new() }))
            }
        })
    }

    pub(super) fn product(&self, rhs: &Self) -> Result<Self> {
        self.times(rhs, &mut Traversal::default())
    }

    // Small products add up over a long sum, so the caller can carry the visits.
    fn times(&self, rhs: &Self, visits: &mut Traversal) -> Result<Self> {
        let (a, b) = (self.expand()?.len(), rhs.expand()?.len());
        check_size(a, b)?;
        visits.add(a * b)?;
        Ok(self.multiply(rhs))
    }

    fn multiply(&self, rhs: &Self) -> Self {
        let mut out = Self::default();
        for (a, x) in self.sparse() {
            for (b, y) in rhs.sparse() {
                out.insert(a.iter().chain(b).cloned().collect(), x * y);
            }
        }
        out
    }

    // Extract integral affine parts. Consistent remainders let finite
    // differences cancel identical floors even for negative arguments.
    pub(super) fn floor(f: Affine, d: &Int) -> Self {
        let mut out = Self::default();
        let (f, d) = reduced(f, d);
        let mut remainders = Vec::with_capacity(f.terms().len());
        for (x, v) in f.iter() {
            let (q, r) = v.div_mod_floor(&d);
            remainders.push((x, r));
            out.insert(vec![(Affine::variable(x), Int::one())], Rational::from_integer(q));
        }
        let (q, r) = f.intercept().div_mod_floor(&d);
        out.insert(vec![], Rational::from_integer(q));
        let rest = Affine::from_coefficients(r, remainders);
        if rest.value().is_none() {
            out.insert(vec![(rest, d)], Rational::one());
        }
        out
    }

    pub(super) fn replace(&self, x: Var, v: &Affine) -> Result<Self> {
        self.substitute(x, v, &Int::one())
    }

    pub(super) fn substitute(&self, x: Var, v: &Affine, scale: &Int) -> Result<Self> {
        let mut out = Terms::new();
        let mut visits = Traversal::default();
        for (factors, c) in self.expand()? {
            let mut term = Self::monomial(vec![], c.clone());
            for (f, d) in factors {
                let (a, b) = f.split(x);
                let value = Self::floor(b * scale.clone() + v.clone() * a, &(d * scale));
                term = term.times(&value, &mut visits)?;
            }
            let term = term.into_terms()?;
            visits.add(term.len())?;
            for (factors, c) in term {
                add_term(&mut out, factors, c);
            }
        }
        Ok(Self(Form::Sparse(out)))
    }

    fn choose(self, bound: &Factor, k: usize) -> Result<Self> {
        let mut next = Self::floor(bound.0.clone(), &bound.1);
        next.insert(vec![], Rational::from_integer(Int::from(2) - k));
        self.product(&next.scaled(&Rational::new(Int::one(), k.into())))
    }

    // Sum P(start + step*t) for ceil(lo) <= t <= floor(hi). Splitting
    // periods first makes P polynomial in t. Newton's forward differences
    // give its coefficients in the binomial basis, also valid below zero.
    pub(super) fn integrate(
        &self,
        x: Var,
        start: &Affine,
        step: &Int,
        lo: &Factor,
        hi: &Factor,
    ) -> Result<Self> {
        let degree = self
            .terms()
            .map(|(_, args)| args.iter().filter(|(f, _)| f.contains(x)).count())
            .max()
            .unwrap_or_default();
        check_size(degree + 1, degree + 1)?;
        let mut diff = (0..=degree)
            .map(|i| self.replace(x, &(start.clone() + Affine::constant(step * i))))
            .collect::<Result<Vec<_>>>()?;
        let before = (lo.0.clone() - Affine::constant(1), lo.1.clone());
        let (mut lower, mut upper) = (Self::weight(&[]), Self::weight(&[]));
        let mut result = Self::default();
        for k in 1..=degree + 1 {
            lower = lower.choose(&before, k)?;
            upper = upper.choose(hi, k)?;
            let range = upper.clone().add(lower.clone().negate())?;
            result = result.add(range.product(&diff[0])?)?;
            for i in 0..diff.len() - 1 {
                diff[i] = diff[i + 1].clone().add(std::mem::take(&mut diff[i]).negate())?;
            }
            diff.pop();
        }
        Ok(result)
    }
}
