//! Rational expressions over disjoint integer guards. Products stay factored.
use crate::algebra::{
    Dim, LinearForm, Pieces, PiecewisePolynomial, Point, Polynomial, Set, Side, Space, Union,
};
use crate::name::{Assignment, Var};
use crate::runtime::{self, Workspace};
use crate::solver::{Formula, check_size};
use crate::{Affine, Error, Int, LimitReason, Rational, Result, Values, Work, invalid};
use num_traits::{One, Zero};
use std::collections::BTreeMap;
use std::sync::Arc;

#[derive(Clone, Copy)]
enum Op {
    Add,
    Sub,
    Mul,
}

enum Expr {
    Leaf(Polynomial),
    Count(PiecewisePolynomial),
    Binary(Op, Arc<Expr>, Arc<Expr>),
    Power(Arc<Expr>, u32),
}

#[derive(Clone)]
struct Guards {
    domain: Set,
    pieces: Vec<(Set, Arc<Expr>)>,
    depth: usize,
}

/// A rational-valued function defined exactly on its declared integer domain.
/// Arithmetic intersects domains. Use [`Self::extend_zero`] to enlarge one.
#[derive(Clone)]
pub struct QuasiPolynomial(Guards);

/// A pointwise minimum or maximum over the candidates defined at a point.
#[derive(Clone)]
pub struct QuasiFold {
    guards: Guards,
    maximum: bool,
}

struct Evaluation<'a> {
    space: &'a Space,
    assignment: Assignment,
    cache: BTreeMap<*const Expr, Rational>,
    storage: Workspace,
}

fn validate(domain: &Set, params: &Values) -> Result<()> {
    if let Some(p) = domain.parameters().iter().find(|p| !params.contains_key(p)) {
        return Err(Error::Missing(p.to_string()));
    }
    if domain.parameters().len() != params.len() {
        return Err(invalid("unknown parameter"));
    }
    Ok(())
}

impl<'a> Evaluation<'a> {
    fn new(point: &'a Point, params: &Values) -> Result<Self> {
        if point.coordinates.len() != point.space.arity() {
            return Err(invalid("incorrect point arity"));
        }
        let coordinates = Side::Input.vars(point.space.arity()).zip(point.coordinates.iter());
        let values = params.iter().map(|(&p, v)| (Var::Parameter(p), v));
        let mut storage = Workspace::for_model(0)?;
        storage.include::<(Var, Int)>(point.coordinates.len() + params.len())?;
        let mut assignment = Assignment::new();
        for (x, v) in coordinates.chain(values) {
            Polynomial::check_bits(v.bits())?;
            assignment.insert(x, v.clone());
        }
        Ok(Self { space: &point.space, assignment, cache: BTreeMap::new(), storage })
    }

    fn matches(&self, guard: &Set) -> Result<bool> {
        runtime::region()?;
        let Some(f) = guard.0.get(self.space) else { return Ok(false) };
        for atom in f.clauses().iter().flatten() {
            let mut bits = atom.0.intercept().bits();
            for (x, a) in atom.0.iter() {
                let width = self.assignment.get(&x).map_or(0, Int::bits);
                bits = bits.max(width.saturating_add(a.bits())).saturating_add(1);
            }
            Polynomial::check_bits(bits)?;
        }
        f.replace(|x| {
            self.assignment
                .get(&x)
                .map_or_else(|| Affine::variable(x), |v| Affine::constant(v.clone()))
        })
        .feasible()
    }

    fn count(&self, count: &PiecewisePolynomial) -> Result<Rational> {
        for (guard, leaf) in count.pieces() {
            if self.matches(guard)? {
                return leaf.checked_value(&self.assignment);
            }
        }
        Ok(Rational::zero())
    }

    // Reserve both integer magnitudes before allocating a potentially large result.
    fn reserve(&mut self, bits: u64) -> Result<()> {
        Polynomial::check_bits(bits)?;
        if bits > 63 {
            self.storage.include::<u64>(2 * usize::try_from(bits.div_ceil(64)).unwrap())?;
        }
        Ok(())
    }

    // Visit shared subexpressions once, regardless of the number of paths to them.
    fn value(&mut self, root: &Arc<Expr>) -> Result<&Rational> {
        let mut stack = vec![(root, false)];
        while let Some((node, ready)) = stack.pop() {
            let key = Arc::as_ptr(node);
            if self.cache.contains_key(&key) {
                continue;
            }
            if !ready {
                runtime::region()?;
                self.storage.include::<(usize, Rational)>(1)?;
                stack.push((node, true));
                match &**node {
                    Expr::Binary(_, a, b) => stack.extend([(b, false), (a, false)]),
                    Expr::Power(a, _) => stack.push((a, false)),
                    _ => {}
                }
                continue;
            }
            let value = match &**node {
                Expr::Leaf(p) => {
                    let value = p.checked_value(&self.assignment)?;
                    self.reserve(Polynomial::width(&value))?;
                    value
                }
                Expr::Count(c) => {
                    let value = self.count(c)?;
                    self.reserve(Polynomial::width(&value))?;
                    value
                }
                Expr::Binary(op, a, b) => {
                    let (a, b) = (Arc::as_ptr(a), Arc::as_ptr(b));
                    self.reserve(
                        Polynomial::width(&self.cache[&a]) + Polynomial::width(&self.cache[&b]) + 1,
                    )?;
                    let (a, b) = (&self.cache[&a], &self.cache[&b]);
                    match op {
                        Op::Add => a + b,
                        Op::Sub => a - b,
                        Op::Mul => a * b,
                    }
                }
                Expr::Power(a, k) => {
                    let key = Arc::as_ptr(a);
                    self.reserve(
                        Polynomial::width(&self.cache[&key]).saturating_mul(u64::from(*k)),
                    )?;
                    let a = &self.cache[&key];
                    Rational::new(a.numer().pow(*k), a.denom().pow(*k))
                }
            };
            self.cache.insert(key, value);
        }
        Ok(&self.cache[&Arc::as_ptr(root)])
    }
}

fn best(previous: Option<Rational>, value: Rational, maximum: bool) -> Rational {
    match previous {
        Some(x) if maximum => x.max(value),
        Some(x) => x.min(value),
        None => value,
    }
}

impl Guards {
    fn depth(&self) -> Result<usize> {
        // Arc destruction follows the longest path even though evaluation is iterative.
        if self.depth >= 1024 {
            return Err(Error::Limit(LimitReason::PresburgerExpansion));
        }
        Ok(self.depth + 1)
    }

    fn restrict(&self, domain: &Set) -> Result<Self> {
        let mut pieces = Vec::new();
        for (guard, expr) in &self.pieces {
            runtime::region()?;
            let part = guard.intersection(domain)?;
            if !part.is_empty()? {
                pieces.push((part, Arc::clone(expr)));
            }
        }
        Ok(Self { domain: self.domain.intersection(domain)?, pieces, depth: self.depth })
    }

    fn evaluate(&self, point: &Point, params: &Values, maximum: bool) -> Result<Option<Rational>> {
        validate(&self.domain, params)?;
        let mut evaluation = Evaluation::new(point, params)?;
        let mut result = None;
        for (guard, expr) in &self.pieces {
            if evaluation.matches(guard)? {
                result = Some(best(result, evaluation.value(expr)?.clone(), maximum));
            }
        }
        Ok(result)
    }

    fn join(&self, other: &Self) -> Result<Self> {
        let n = self.pieces.len().saturating_add(other.pieces.len());
        check_size(n, 1)?;
        runtime::charge_many(Work::Region, n)?;
        Ok(Self {
            domain: self.domain.union(&other.domain),
            pieces: self.pieces.iter().chain(&other.pieces).cloned().collect(),
            depth: self.depth.max(other.depth),
        })
    }
}

fn extremum(
    domain: &Set,
    params: &Values,
    limit: usize,
    maximum: bool,
    mut evaluate: impl FnMut(&Point) -> Result<Option<Rational>>,
) -> Result<Option<Rational>> {
    validate(domain, params)?;
    let mut result = None;
    for point in domain.points(params, limit)? {
        if let Some(value) = evaluate(&point)? {
            result = Some(best(result, value, maximum));
        }
    }
    Ok(result)
}

macro_rules! extrema {
    () => {
        /// Exact minimum by enumeration at fixed parameters. Empty domains give `None`.
        pub fn minimum(&self, params: &Values, limit: usize) -> Result<Option<Rational>> {
            extremum(self.domain(), params, limit, false, |p| self.evaluate(p, params))
        }

        /// Exact maximum by enumeration at fixed parameters. Empty domains give `None`.
        pub fn maximum(&self, params: &Values, limit: usize) -> Result<Option<Rational>> {
            extremum(self.domain(), params, limit, true, |p| self.evaluate(p, params))
        }
    };
}

impl QuasiPolynomial {
    fn leaf(domain: &Set, expr: Expr) -> Result<Self> {
        runtime::region()?;
        Ok(Self(Guards {
            domain: domain.clone(),
            pieces: vec![(domain.clone(), Arc::new(expr))],
            depth: 1,
        }))
    }

    /// Constant on exactly `domain`.
    pub fn constant(domain: &Set, value: Rational) -> Result<Self> {
        Polynomial::check_bits(Polynomial::width(&value))?;
        Self::leaf(domain, Expr::Leaf(Polynomial::monomial(Vec::new(), value)))
    }

    /// Floor of an affine numerator divided by a positive integer. Input positions
    /// run left to right. Parameter positions follow `domain.parameters()`.
    pub fn floor(domain: &Set, numerator: &LinearForm, divisor: Int) -> Result<Self> {
        if divisor <= Int::ZERO {
            return Err(invalid("expected a positive floor divisor"));
        }
        Polynomial::check_bits(divisor.bits().max(numerator.constant.bits()))?;
        let n = domain.spaces().map(Space::arity).min().unwrap_or(0);
        let mut terms = Vec::new();
        for (dim, coefficient) in &numerator.terms {
            Polynomial::check_bits(coefficient.bits())?;
            let x = match *dim {
                Dim::Param(i) if i < domain.parameters().len() => {
                    Var::Parameter(domain.parameters()[i])
                }
                Dim::Input(i) if i < n => Side::Input.var(i),
                _ => return Err(invalid("column outside quasipolynomial domain")),
            };
            terms.push((x, coefficient.clone()));
        }
        let f = Affine::from_coefficients(numerator.constant.clone(), terms);
        let p = Polynomial::monomial(vec![(f, divisor)], Rational::one());
        Self::leaf(domain, Expr::Leaf(p))
    }

    /// Count on the anonymous scalar tuple `[]`, including its implicit zero region.
    pub fn from_count(count: &PiecewisePolynomial) -> Result<Self> {
        runtime::charge_many(Work::Region, count.pieces().len())?;
        let everywhere =
            Union(Pieces::from([(Space::SCALAR, Formula::all([]))]), count.parameters.clone());
        Self::leaf(&everywhere, Expr::Count(count.clone()))
    }

    fn binary(&self, other: &Self, op: Op) -> Result<Self> {
        if !self.domain().spaces().eq(other.domain().spaces()) {
            return Err(invalid("incompatible tuple signatures"));
        }
        let depth = self.0.depth()?.max(other.0.depth()?);
        check_size(self.0.pieces.len(), other.0.pieces.len())?;
        let mut pieces = Vec::new();
        for (left, a) in &self.0.pieces {
            for (right, b) in &other.0.pieces {
                runtime::region()?;
                let guard = left.intersection(right)?;
                if !guard.is_empty()? {
                    pieces.push((guard, Arc::new(Expr::Binary(op, Arc::clone(a), Arc::clone(b)))));
                }
            }
        }
        let domain = self.domain().intersection(other.domain())?;
        Ok(Self(Guards { domain, pieces, depth }))
    }

    pub fn add(&self, other: &Self) -> Result<Self> {
        self.binary(other, Op::Add)
    }

    pub fn sub(&self, other: &Self) -> Result<Self> {
        self.binary(other, Op::Sub)
    }

    pub fn mul(&self, other: &Self) -> Result<Self> {
        self.binary(other, Op::Mul)
    }

    /// Raise each defined value to a nonnegative integer power, including 0⁰ = 1.
    pub fn pow(&self, exponent: u32) -> Result<Self> {
        if exponent == 0 {
            return Self::constant(self.domain(), Rational::one());
        }
        let depth = self.0.depth()?;
        runtime::charge_many(Work::Region, self.0.pieces.len())?;
        let pieces = self
            .0
            .pieces
            .iter()
            .map(|(g, x)| (g.clone(), Arc::new(Expr::Power(Arc::clone(x), exponent))))
            .collect();
        Ok(Self(Guards { domain: self.domain().clone(), pieces, depth }))
    }

    /// Keep both functions. Reject any overlap, even when values agree.
    pub fn union(&self, other: &Self) -> Result<Self> {
        if !self.domain().intersection(other.domain())?.is_empty()? {
            return Err(invalid("overlapping quasipolynomial domains"));
        }
        Ok(Self(self.0.join(&other.0)?))
    }

    /// Extend to a superset, assigning zero only to newly included points.
    pub fn extend_zero(&self, domain: &Set) -> Result<Self> {
        if !self.domain().is_subset(domain)? {
            return Err(invalid("zero extension requires a superset"));
        }
        let extra = domain.difference(self.domain())?;
        let zero = Self::constant(&extra, Rational::zero())?;
        Ok(Self(self.0.join(&zero.0)?))
    }

    pub fn domain(&self) -> &Set {
        &self.0.domain
    }

    pub fn restrict(&self, domain: &Set) -> Result<Self> {
        Ok(Self(self.0.restrict(domain)?))
    }

    /// Return `None` outside the domain. Bind every declared parameter exactly once.
    pub fn evaluate(&self, point: &Point, params: &Values) -> Result<Option<Rational>> {
        self.0.evaluate(point, params, false)
    }

    extrema!();
}

impl QuasiFold {
    fn new(candidates: &[QuasiPolynomial], maximum: bool) -> Result<Self> {
        let n = candidates.iter().map(|p| p.0.pieces.len()).sum();
        check_size(n, 1)?;
        runtime::charge_many(Work::Region, n)?;
        let domain = Set::union_all(candidates.iter().map(QuasiPolynomial::domain));
        let pieces = candidates.iter().flat_map(|p| p.0.pieces.iter().cloned()).collect();
        let depth = candidates.iter().map(|p| p.0.depth).max().unwrap_or(0);
        Ok(Self { guards: Guards { domain, pieces, depth }, maximum })
    }

    pub fn min(candidates: &[QuasiPolynomial]) -> Result<Self> {
        Self::new(candidates, false)
    }

    pub fn max(candidates: &[QuasiPolynomial]) -> Result<Self> {
        Self::new(candidates, true)
    }

    pub fn domain(&self) -> &Set {
        &self.guards.domain
    }

    pub fn restrict(&self, domain: &Set) -> Result<Self> {
        Ok(Self { guards: self.guards.restrict(domain)?, maximum: self.maximum })
    }

    /// Merge the alternatives of two minima or two maxima.
    pub fn combine(&self, other: &Self) -> Result<Self> {
        if self.maximum != other.maximum {
            return Err(invalid("incompatible fold directions"));
        }
        Ok(Self { guards: self.guards.join(&other.guards)?, maximum: self.maximum })
    }

    /// Evaluate all alternatives defined at this point. None may be defined.
    pub fn evaluate(&self, point: &Point, params: &Values) -> Result<Option<Rational>> {
        self.guards.evaluate(point, params, self.maximum)
    }

    extrema!();
}
