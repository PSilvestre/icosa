//! An integer affine form. Most forms have at most four terms; they stay inline.
use crate::name::{Assignment, Name, Values, Var};
use crate::{Error, Int, Result};
use num_integer::Integer;
use num_traits::{One, Zero};
use smallvec::{SmallVec, smallvec};
use std::cmp::Ordering;
use std::ops::{Add, Mul, Neg, Sub};

type Terms = SmallVec<[(Var, Int); 4]>;

/// An affine form of integer variables. The terms are sorted by variable and no coefficient
/// is zero, so equal forms are equal values.
#[derive(Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Affine {
    terms: Terms,
    constant: Int,
}

impl Affine {
    /// Write a signed sum in variable order, leaving names to the caller.
    pub(crate) fn write_named<T: std::fmt::Display>(
        &self,
        out: &mut impl std::fmt::Write,
        name: impl Fn(Var) -> T,
    ) -> std::fmt::Result {
        use num_traits::Signed;
        if let Some(value) = self.value() {
            return write!(out, "{value}");
        }
        for (i, (x, c)) in self.iter().enumerate() {
            if i > 0 {
                out.write_str(if c.is_negative() { " - " } else { " + " })?;
            } else if c.is_negative() {
                out.write_str("-")?;
            }
            if !c.abs().is_one() {
                write!(out, "{} * ", c.abs())?;
            }
            write!(out, "{}", name(x))?;
        }
        let b = self.intercept();
        if !b.is_zero() {
            write!(out, " {} {}", if b.is_negative() { "-" } else { "+" }, b.abs())?;
        }
        Ok(())
    }

    pub fn constant(value: impl Into<Int>) -> Self {
        Self { terms: Terms::new(), constant: value.into() }
    }

    pub fn parameter(name: Name) -> Self {
        Self::variable(Var::Parameter(name))
    }

    pub(crate) fn variable(x: Var) -> Self {
        Self { terms: smallvec![(x, Int::one())], constant: Int::zero() }
    }

    /// The sum of the constant and the terms. A variable can occur more than once.
    pub(crate) fn from_coefficients(
        constant: Int,
        terms: impl IntoIterator<Item = (Var, Int)>,
    ) -> Self {
        let mut terms: Terms = terms.into_iter().collect();
        terms.sort_by_key(|term| term.0);
        terms.dedup_by(|next, prev| {
            if next.0 != prev.0 {
                return false;
            }
            prev.1 += std::mem::take(&mut next.1);
            true
        });
        terms.retain(|term| !term.1.is_zero());
        Self { terms, constant }
    }

    /// The form of a row [a..., b], with one column for each variable and the constant last.
    pub(crate) fn from_row(row: &[Int], variables: impl IntoIterator<Item = Var>) -> Self {
        let (constant, coefficients) = row.split_last().unwrap();
        let terms = variables.into_iter().zip(coefficients).map(|(x, a)| (x, a.clone()));
        Self::from_coefficients(constant.clone(), terms)
    }

    /// The sum of `values` scaled by `coefficients`.
    pub(crate) fn combination<'a>(
        coefficients: &[Int],
        values: impl IntoIterator<Item = &'a Self>,
    ) -> Self {
        let scaled = coefficients.iter().zip(values).map(|(c, f)| f.clone() * c.clone());
        scaled.fold(Self::default(), |sum, f| sum + f)
    }

    pub fn intercept(&self) -> &Int {
        &self.constant
    }

    /// Separate the offset from a homogeneous form without copying the terms.
    pub(crate) fn into_linear(mut self) -> (Int, Self) {
        (std::mem::take(&mut self.constant), self)
    }

    pub(super) fn shift(&mut self, amount: Int) {
        self.constant += amount;
    }

    /// Divide a form whose variable coefficients are multiples of a positive divisor.
    pub(crate) fn divide_floor(&mut self, divisor: &Int) {
        self.constant = self.constant.div_floor(divisor);
        self.map_coefficients(|a| *a /= divisor);
    }

    pub(super) fn reduce_mod(&mut self, period: &Int, centered: bool) {
        self.constant %= period;
        self.map_coefficients(|c| {
            if centered {
                *c = c.mod_floor(period);
                if &*c * 2 > *period {
                    *c -= period;
                }
            } else {
                *c %= period;
            }
        });
    }

    /// The root and slope sign of a single-variable form with unit slope.
    pub(super) fn unit_root(&self) -> Option<(Var, Int, bool)> {
        let [(x, c)] = self.terms() else { return None };
        (c.bits() == 1).then(|| (*x, -&self.constant * c, c < &Int::ZERO))
    }

    /// The value of this form where a parallel or opposite form vanishes.
    pub(crate) fn at_zero_of(&self, other: &Self) -> Option<Int> {
        if self.terms == other.terms {
            Some(&self.constant - &other.constant)
        } else {
            self.bound_width(other)
        }
    }

    /// Width between two opposite nonnegative bounds.
    pub(super) fn bound_width(&self, other: &Self) -> Option<Int> {
        self.cmp_opposite(other).is_eq().then(|| &self.constant + &other.constant)
    }

    /// The parameter terms in name order.
    pub fn parameters(&self) -> impl Iterator<Item = (Name, &Int)> {
        self.iter().filter_map(|(x, a)| match x {
            Var::Parameter(name) => Some((name, a)),
            _ => None,
        })
    }

    /// The value at parameter values. Every variable must be a parameter with a value.
    pub fn evaluate(&self, values: &Values) -> Result<Int> {
        self.evaluate_by(|x| match x {
            Var::Parameter(name) => values.get(&name),
            _ => None,
        })
    }

    pub(crate) fn evaluate_at(&self, point: &Assignment) -> Result<Int> {
        self.evaluate_by(|x| point.get(&x))
    }

    pub(super) fn evaluate_by<'v>(&self, value: impl Fn(Var) -> Option<&'v Int>) -> Result<Int> {
        let mut result = self.constant.clone();
        for (x, a) in self.iter() {
            result += a * value(x).ok_or_else(|| Error::Missing(x.to_string()))?;
        }
        Ok(result)
    }

    pub(crate) fn iter(&self) -> impl ExactSizeIterator<Item = (Var, &Int)> {
        self.terms.iter().map(|(x, a)| (*x, a))
    }

    pub(crate) fn terms(&self) -> &[(Var, Int)] {
        &self.terms
    }

    pub(crate) fn variables(&self) -> impl Iterator<Item = Var> + '_ {
        self.terms.iter().map(|(x, _)| *x)
    }

    fn position(&self, x: Var) -> std::result::Result<usize, usize> {
        self.terms.binary_search_by(|(y, _)| y.cmp(&x))
    }

    pub(crate) fn coefficient(&self, x: Var) -> Option<&Int> {
        Some(&self.terms[self.position(x).ok()?].1)
    }

    pub(crate) fn contains(&self, x: Var) -> bool {
        self.position(x).is_ok()
    }

    /// The constant of a form without terms.
    pub(crate) fn value(&self) -> Option<&Int> {
        self.terms.is_empty().then_some(&self.constant)
    }

    /// The coefficient of `x` and the rest of the form.
    pub(crate) fn split(&self, x: Var) -> (Int, Self) {
        self.split_term(x).unwrap_or_else(|| (Int::zero(), self.clone()))
    }

    pub(crate) fn split_term(&self, x: Var) -> Option<(Int, Self)> {
        let i = self.position(x).ok()?;
        let mut terms = self.terms.clone();
        let (_, a) = terms.remove(i);
        Some((a, Self { terms, constant: self.constant.clone() }))
    }

    /// Substitute `f(x)` for each variable `x`.
    pub(crate) fn replace(&self, f: &impl Fn(Var) -> Self) -> Self {
        let mut sum = Self::constant(self.constant.clone());
        for (x, a) in self.iter() {
            let value = f(x);
            if value.terms.is_empty() {
                sum.constant += value.constant * a;
            } else {
                sum = sum + value * a.clone();
            }
        }
        sum
    }

    /// Rename each variable. Two variables with one new name add their coefficients.
    pub(crate) fn rename(&self, f: impl Fn(Var) -> Var) -> Self {
        if self.variables().all(|x| f(x) == x) {
            return self.clone();
        }
        Self::from_coefficients(self.constant.clone(), self.iter().map(|(x, a)| (f(x), a.clone())))
    }

    pub(super) fn remove(&mut self, x: Var) -> Option<Int> {
        let i = self.position(x).ok()?;
        Some(self.terms.remove(i).1)
    }

    /// Change each coefficient. A coefficient that becomes zero goes.
    fn map_coefficients(&mut self, mut f: impl FnMut(&mut Int)) {
        for (_, a) in &mut self.terms {
            f(a);
        }
        self.terms.retain(|term| !term.1.is_zero());
    }

    /// Remove every term and keep the constant.
    pub(super) fn clear_terms(&mut self) {
        self.terms.clear();
    }

    /// Order these terms against the negated terms of `other`, as `Ord` orders terms.
    pub(super) fn cmp_opposite(&self, other: &Self) -> Ordering {
        for ((x, a), (y, b)) in self.terms.iter().zip(&other.terms) {
            let order = x.cmp(y).then_with(|| a.cmp(&-b));
            if order.is_ne() {
                return order;
            }
        }
        self.terms.len().cmp(&other.terms.len())
    }
}

impl Add for Affine {
    type Output = Self;
    fn add(mut self, rhs: Self) -> Self {
        self.constant += rhs.constant;
        if rhs.terms.is_empty() {
            return self;
        }
        if self.terms.is_empty() {
            self.terms = rhs.terms;
            return self;
        }
        if self.terms.last().unwrap().0 < rhs.terms[0].0 {
            self.terms.extend(rhs.terms);
            return self;
        }
        if rhs.terms.len() == 1 {
            let (x, a) = rhs.terms.into_iter().next().unwrap();
            match self.position(x) {
                Ok(i) => {
                    self.terms[i].1 += a;
                    if self.terms[i].1.is_zero() {
                        self.terms.remove(i);
                    }
                }
                Err(i) => self.terms.insert(i, (x, a)),
            }
            return self;
        }
        let mut sum = Terms::with_capacity(self.terms.len() + rhs.terms.len());
        let mut right = rhs.terms.into_iter().peekable();
        for (x, mut a) in self.terms.drain(..) {
            while let Some(term) = right.next_if(|(y, _)| *y < x) {
                sum.push(term);
            }
            if let Some((_, b)) = right.next_if(|(y, _)| *y == x) {
                a += b;
            }
            if !a.is_zero() {
                sum.push((x, a));
            }
        }
        sum.extend(right);
        self.terms = sum;
        self
    }
}

impl Neg for Affine {
    type Output = Self;
    fn neg(mut self) -> Self {
        for (_, a) in &mut self.terms {
            *a = -&*a;
        }
        self.constant = -&self.constant;
        self
    }
}

impl Sub for Affine {
    type Output = Self;
    fn sub(self, rhs: Self) -> Self {
        self + -rhs
    }
}

impl Mul<Int> for Affine {
    type Output = Self;
    fn mul(mut self, scale: Int) -> Self {
        if scale.is_one() {
            return self;
        }
        if scale.is_zero() {
            return Self::default();
        }
        for (_, a) in &mut self.terms {
            *a *= &scale;
        }
        self.constant *= &scale;
        self
    }
}
