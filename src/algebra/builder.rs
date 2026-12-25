//! Construct predicates and tuple expressions without generating text.
//! Named variables bind once across both endpoints of a relation.

use super::{Pieces, Point, Relation, Set, Side, Space, Union};
use crate::name::Var;
use crate::solver::{Atom, Formula};
use crate::{Affine, Int, Name, Result, invalid};
use num_integer::Integer;
use num_traits::Signed;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::{self, Display, Formatter};
use std::ops::{Add, Mul, Neg, Rem, Sub};

/// Construct a symbolic domain and dependencies without building text.
///
/// ```
/// use icosa::{Builder, Expr, Problem, Rule, tuple};
///
/// let b = Builder::new(["N"])?;
/// let [i, n] = ["i", "N"].map(Expr::var);
/// let a = tuple("A", [&i]);
/// let domain = b.set(a.clone(), [i.ge(0), i.lt(&n)])?;
/// let next = b.relation(a, tuple("A", [&i + 1]), [])?;
/// let problem = Problem::new(domain, [Rule::before("next", next)])?;
/// assert!(problem.rules()[0].pairs().is_injective()?);
/// # Ok::<(), icosa::Error>(())
/// ```
///
/// Variables in the parameter list stay free. Other variables in the
/// coordinates bind locally to the current set or relation piece.
#[derive(Clone, Debug, Default)]
pub struct Builder {
    names: BTreeMap<Name, Binding>,
}

#[derive(Clone, Debug)]
pub struct Tuple(Name, Vec<Expr>);

/// A symbolic integer expression. Division and remainder use a positive divisor.
#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct Expr(Term);

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
#[serde(rename_all = "snake_case")]
enum Term {
    Parameter(Name),
    Linear(#[serde(serialize_with = "write_linear", deserialize_with = "read_linear")] Affine),
    Sum(Box<Expr>, Box<Expr>),
    Scale(Box<Expr>, Int),
    Floor(Box<Expr>, #[serde(deserialize_with = "positive")] Int),
    Modulo(Box<Expr>, #[serde(deserialize_with = "positive")] Int),
    Minimum(Box<Expr>, Box<Expr>),
}

/// The intercept and the terms of a linear form in name order.
type LinearTerms = (Int, Vec<(Name, Int)>);

fn write_linear<S: serde::Serializer>(
    value: &Affine,
    serializer: S,
) -> std::result::Result<S::Ok, S::Error> {
    let terms = value.iter().map(|(x, k)| match x {
        Var::Parameter(name) => Ok((name, k)),
        _ => Err(serde::ser::Error::custom(format!("invalid symbol {x}"))),
    });
    let terms = terms.collect::<std::result::Result<Vec<_>, S::Error>>()?;
    serde::Serialize::serialize(&(value.intercept(), terms), serializer)
}

fn read_linear<'de, D: serde::Deserializer<'de>>(
    deserializer: D,
) -> std::result::Result<Affine, D::Error> {
    let (constant, terms): LinearTerms = serde::Deserialize::deserialize(deserializer)?;
    // The anonymous name comes before every other name.
    let mut previous = Name::ANONYMOUS;
    for (name, k) in &terms {
        if *name <= previous || *k == Int::ZERO {
            return Err(serde::de::Error::custom("expected nonzero terms in strict name order"));
        }
        previous = *name;
    }
    let terms = terms.into_iter().map(|(name, k)| (Var::Parameter(name), k));
    Ok(Affine::from_coefficients(constant, terms))
}

fn positive<'de, D: serde::Deserializer<'de>>(
    deserializer: D,
) -> std::result::Result<Int, D::Error> {
    let divisor: Int = serde::Deserialize::deserialize(deserializer)?;
    if divisor.is_positive() {
        Ok(divisor)
    } else {
        Err(serde::de::Error::custom("divisor must be positive"))
    }
}

#[derive(Clone, Debug)]
pub struct Predicate(Condition);

#[derive(Clone, Debug)]
enum Condition {
    Compare(Box<(Expr, Comparison, Expr)>),
    And(Box<Predicate>, Box<Predicate>),
    Or(Box<Predicate>, Box<Predicate>),
    Not(Box<Predicate>),
}

impl Display for Tuple {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        let axes: Vec<_> = self.1.iter().map(ToString::to_string).collect();
        write!(f, "{}[{}]", self.0, axes.join(", "))
    }
}

impl Display for Predicate {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match &self.0 {
            Condition::Compare(comparison) => {
                let (x, test, y) = &**comparison;
                let op = match test {
                    Comparison::Lt => "<",
                    Comparison::Le => "<=",
                    Comparison::Eq => "==",
                    Comparison::Ne => "!=",
                    Comparison::Ge => ">=",
                    Comparison::Gt => ">",
                };
                write!(f, "{x} {op} {y}")
            }
            Condition::And(a, b) => write!(f, "({a}) & ({b})"),
            Condition::Or(a, b) => write!(f, "({a}) | ({b})"),
            Condition::Not(x) => write!(f, "~({x})"),
        }
    }
}

impl Expr {
    fn negated(&self) -> Option<&Self> {
        match &self.0 {
            Term::Scale(x, c) if *c == -Int::ONE => Some(x),
            _ => None,
        }
    }

    fn grouped(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match &self.0 {
            Term::Parameter(_) | Term::Minimum(..) => write!(f, "{self}"),
            Term::Linear(x)
                if x.value().is_some()
                    || matches!(x.terms(), [(_, k)] if *k == Int::ONE && x.intercept() == &Int::ZERO) =>
            {
                write!(f, "{self}")
            }
            _ => write!(f, "({self})"),
        }
    }
}

impl Display for Expr {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match &self.0 {
            Term::Parameter(name) => write!(f, "{name}"),
            Term::Linear(x) => x.write_named(f, |name| name),
            Term::Sum(x, y) => match y.negated() {
                Some(rhs) => {
                    write!(f, "{x} - ")?;
                    rhs.grouped(f)
                }
                None => write!(f, "{x} + {y}"),
            },
            Term::Scale(x, c) if *c == -Int::ONE => {
                if let Term::Minimum(a, b) = &x.0
                    && let (Some(a), Some(b)) = (a.negated(), b.negated())
                {
                    return write!(f, "max({a}, {b})");
                }
                f.write_str("-")?;
                x.grouped(f)
            }
            Term::Scale(x, c) => {
                write!(f, "{c} * ")?;
                x.grouped(f)
            }
            Term::Floor(x, d) | Term::Modulo(x, d) => {
                x.grouped(f)?;
                write!(f, " {} {d}", if matches!(self.0, Term::Floor(..)) { "//" } else { "%" })
            }
            Term::Minimum(a, b) => write!(f, "min({a}, {b})"),
        }
    }
}

impl Predicate {
    fn lower(self, scope: &mut Scope) -> Result<Formula> {
        match self.0 {
            Condition::Compare(comparison) => {
                let (x, test, y) = *comparison;
                let (a, b) = match test {
                    Comparison::Lt | Comparison::Le => (y, x),
                    _ => (x, y),
                };
                let delta = a.lower(scope)? - b.lower(scope)?;
                Ok(Formula::all([match test {
                    Comparison::Ge | Comparison::Le => Atom::ge(delta),
                    Comparison::Gt | Comparison::Lt => Atom::ge(delta - Affine::constant(1)),
                    Comparison::Eq => Atom::eq(delta),
                    Comparison::Ne => Atom::ne(delta),
                }]))
            }
            Condition::And(a, b) => a.lower(scope)?.and(&b.lower(scope)?),
            Condition::Or(a, b) => {
                let mut left = a.lower(scope)?;
                left.append(b.lower(scope)?);
                Ok(left)
            }
            Condition::Not(a) => Formula::all([]).minus(&a.lower(scope)?),
        }
    }
}

impl std::ops::BitAnd for Predicate {
    type Output = Self;
    fn bitand(self, rhs: Self) -> Self {
        Self(Condition::And(Box::new(self), Box::new(rhs)))
    }
}
impl std::ops::BitOr for Predicate {
    type Output = Self;
    fn bitor(self, rhs: Self) -> Self {
        Self(Condition::Or(Box::new(self), Box::new(rhs)))
    }
}
impl std::ops::Not for Predicate {
    type Output = Self;
    fn not(self) -> Self {
        Self(Condition::Not(Box::new(self)))
    }
}

#[derive(Clone, Copy, Debug)]
enum Comparison {
    Lt,
    Le,
    Eq,
    Ne,
    Ge,
    Gt,
}

pub fn tuple(name: impl Into<Name>, axes: impl IntoIterator<Item = impl Into<Expr>>) -> Tuple {
    Tuple(name.into(), axes.into_iter().map(Into::into).collect())
}

/// Apply the same predicates independently to each tuple and form their union.
///
/// ```
/// use icosa::{Expr, set, tuple};
/// let i = Expr::var("i");
/// let n = Expr::param("N");
/// let domain = set([tuple("A", [&i]), tuple("C", [&i])], [i.ge(0), i.lt(n)])?;
/// let data = tuple("A", [&i]).to(tuple("C", [&i]), [])?;
/// let outputs = data.image(&domain)?;
/// assert!(outputs.is_equal(&"[N] -> { C[i] : 0 <= i < N }".parse()?)?);
/// # Ok::<(), icosa::Error>(())
/// ```
pub fn set(
    tuples: impl IntoIterator<Item = Tuple>,
    guards: impl IntoIterator<Item = Predicate>,
) -> Result<Set> {
    let builder = Builder::default();
    let guards: Vec<_> = guards.into_iter().collect();
    tuples.into_iter().map(|t| builder.set(t, guards.iter().cloned())).collect()
}

impl Tuple {
    /// Evaluate each coordinate at the supplied index and parameter values.
    pub fn evaluate(&self, values: &crate::Values) -> Result<Point> {
        let space = Space::tuple(self.0, self.1.len())?;
        let coordinates = self.1.iter().map(|x| x.evaluate(values)).collect::<Result<_>>()?;
        Ok(Point { space, coordinates })
    }

    /// Bind coordinates across both endpoints, keeping explicit parameters free.
    pub fn to(self, target: Self, guards: impl IntoIterator<Item = Predicate>) -> Result<Relation> {
        Builder::default().relation(self, target, guards)
    }

    pub fn scalar(name: impl Into<Name>) -> Self {
        Self(name.into(), Vec::new())
    }
}

impl Expr {
    /// Evaluate with exact integer arithmetic and mathematical floor division.
    pub fn evaluate(&self, values: &crate::Values) -> Result<Int> {
        Ok(match &self.0 {
            Term::Parameter(name) => Affine::parameter(*name).evaluate(values)?,
            Term::Linear(x) => x.evaluate(values)?,
            Term::Sum(x, y) => x.evaluate(values)? + y.evaluate(values)?,
            Term::Scale(x, k) => x.evaluate(values)? * k,
            Term::Minimum(x, y) => x.evaluate(values)?.min(y.evaluate(values)?),
            Term::Floor(_, d) | Term::Modulo(_, d) if !d.is_positive() => {
                return Err(invalid("divisor must be positive"));
            }
            Term::Floor(x, d) => x.evaluate(values)?.div_floor(d),
            Term::Modulo(x, d) => x.evaluate(values)?.mod_floor(d),
        })
    }

    /// A free parameter, even when it occurs only in a predicate.
    pub fn param(name: impl Into<Name>) -> Self {
        Self(Term::Parameter(name.into()))
    }

    /// A coordinate name, local to one piece unless declared by the builder.
    pub fn var(name: impl Into<Name>) -> Self {
        Affine::parameter(name.into()).into()
    }
    pub fn constant(n: impl Into<Int>) -> Self {
        Affine::constant(n).into()
    }
    #[must_use]
    pub fn floor_div(self, divisor: impl Into<Int>) -> Self {
        Self(Term::Floor(Box::new(self), divisor.into()))
    }
    #[must_use]
    pub fn min(&self, rhs: impl Into<Self>) -> Self {
        Self(Term::Minimum(Box::new(self.clone()), Box::new(rhs.into())))
    }
    #[must_use]
    pub fn max(&self, rhs: impl Into<Self>) -> Self {
        -(-self.clone()).min(-rhs.into())
    }
    fn compare(&self, test: Comparison, other: Self) -> Predicate {
        Predicate(Condition::Compare(Box::new((self.clone(), test, other))))
    }
    pub fn ge(&self, other: impl Into<Self>) -> Predicate {
        self.compare(Comparison::Ge, other.into())
    }
    pub fn gt(&self, other: impl Into<Self>) -> Predicate {
        self.compare(Comparison::Gt, other.into())
    }
    pub fn le(&self, other: impl Into<Self>) -> Predicate {
        self.compare(Comparison::Le, other.into())
    }
    pub fn lt(&self, other: impl Into<Self>) -> Predicate {
        self.compare(Comparison::Lt, other.into())
    }
    pub fn equal(&self, other: impl Into<Self>) -> Predicate {
        self.compare(Comparison::Eq, other.into())
    }
    pub fn different(&self, other: impl Into<Self>) -> Predicate {
        self.compare(Comparison::Ne, other.into())
    }

    fn lower(self, scope: &mut Scope) -> Result<Affine> {
        Ok(match self.0 {
            Term::Parameter(name) => {
                scope.bind(name, Binding::Parameter)?;
                Affine::parameter(name)
            }
            Term::Linear(x) => {
                for y in x.variables() {
                    let Var::Parameter(name) = y else {
                        return Err(invalid(format!("invalid symbol {y}")));
                    };
                    scope.bind(name, Binding::Local)?;
                }
                x
            }
            Term::Minimum(a, b) => {
                let (a, b) = (a.lower(scope)?, b.lower(scope)?);
                scope.definitions.minimum(a, b)
            }
            Term::Sum(a, b) => a.lower(scope)? + b.lower(scope)?,
            Term::Scale(x, k) => x.lower(scope)? * k,
            Term::Floor(x, d) => {
                let x = x.lower(scope)?;
                scope.definitions.divide(x, d)?.0
            }
            Term::Modulo(x, d) => {
                let x = x.lower(scope)?;
                scope.definitions.divide(x, d)?.1
            }
        })
    }
}

impl From<Affine> for Expr {
    fn from(x: Affine) -> Self {
        Self(Term::Linear(x))
    }
}
impl From<Int> for Expr {
    fn from(x: Int) -> Self {
        Self::constant(x)
    }
}
impl From<i32> for Expr {
    fn from(x: i32) -> Self {
        Self::constant(x)
    }
}
impl From<&Expr> for Expr {
    fn from(x: &Self) -> Self {
        x.clone()
    }
}

impl<T: Into<Self>> Add<T> for Expr {
    type Output = Self;
    fn add(self, rhs: T) -> Self {
        Self(Term::Sum(Box::new(self), Box::new(rhs.into())))
    }
}
impl<T: Into<Self>> Sub<T> for Expr {
    type Output = Self;
    fn sub(self, rhs: T) -> Self {
        self + -rhs.into()
    }
}
impl<T: Into<Int>> Mul<T> for Expr {
    type Output = Self;
    fn mul(self, k: T) -> Self {
        Self(Term::Scale(Box::new(self), k.into()))
    }
}
impl<T: Into<Int>> Rem<T> for Expr {
    type Output = Self;
    fn rem(self, d: T) -> Self {
        Self(Term::Modulo(Box::new(self), d.into()))
    }
}
impl Neg for Expr {
    type Output = Self;
    fn neg(self) -> Self {
        self * -1
    }
}

macro_rules! borrowed {
    ($trait:ident, $method:ident, $rhs:ty) => {
        impl<T: Into<$rhs>> $trait<T> for &Expr {
            type Output = Expr;
            fn $method(self, rhs: T) -> Expr {
                self.clone().$method(rhs)
            }
        }
    };
}
borrowed!(Add, add, Expr);
borrowed!(Sub, sub, Expr);
borrowed!(Mul, mul, Int);
borrowed!(Rem, rem, Int);

#[derive(Default)]
pub(crate) struct Definitions {
    constraints: Vec<Option<Formula>>,
    floors: BTreeMap<Var, [Atom; 2]>,
    quotients: BTreeMap<(Affine, Int), usize>,
    minima: BTreeMap<(Affine, Affine), usize>,
}

impl Definitions {
    pub(crate) fn len(&self) -> usize {
        self.constraints.len()
    }

    pub(crate) fn require(&mut self, formula: Formula) {
        self.constraints.push(Some(formula));
    }

    pub(crate) fn fresh(&mut self) -> Affine {
        let id = self.len();
        self.constraints.push(None);
        Affine::variable(Self::temporary(id))
    }

    pub(crate) fn constrained(&self) -> bool {
        !self.floors.is_empty() || self.constraints.iter().any(Option::is_some)
    }

    pub(crate) fn temporary(id: usize) -> Var {
        Var::Temporary(u32::try_from(id).expect("fewer than 2^32 definitions"))
    }

    pub(crate) fn minimum(&mut self, a: Affine, b: Affine) -> Affine {
        // Each distinct minimum needs just one choice of branch per scope.
        let delta = b.clone() - a.clone();
        if let Some(d) = delta.value() {
            return if d.is_negative() { b } else { a };
        }
        let next = self.len();
        let key = if a <= b { (a.clone(), b.clone()) } else { (b.clone(), a.clone()) };
        let id = *self.minima.entry(key).or_insert(next);
        let q = Affine::variable(Self::temporary(id));
        if id != next {
            return q;
        }
        let mut choice = Formula::all([Atom::ge(delta.clone()), Atom::eq(q.clone() - a)]);
        choice.union(&Formula::all([
            Atom::ge(-delta - Affine::constant(1)),
            Atom::eq(q.clone() - b),
        ]));
        self.require(choice);
        q
    }

    pub(crate) fn divide(&mut self, x: Affine, d: Int) -> Result<(Affine, Affine)> {
        if !d.is_positive() {
            return Err(invalid("divisor must be positive"));
        }
        // A quotient is unique for a given numerator and positive divisor.
        // Share its bounds across uses, including remainders and nested floors.
        let next = self.len();
        let id = *self.quotients.entry((x.clone(), d.clone())).or_insert(next);
        let q = Affine::variable(Self::temporary(id));
        let r = x - q.clone() * d.clone();
        if id == next {
            self.constraints.push(None);
            self.floors.insert(Self::temporary(id), Atom::remainder_bounds(r.clone(), d));
        }
        Ok((q, r))
    }

    pub(crate) fn apply(&mut self, start: usize, mut f: Formula) -> Result<Formula> {
        // An existential or tuple can reuse local names once this scope ends.
        self.quotients.retain(|_, id| *id < start);
        self.minima.retain(|_, id| *id < start);
        let floors = self.floors.split_off(&Self::temporary(start));
        for guard in self.constraints.drain(start..).flatten() {
            f = f.conjoin(guard)?;
        }
        Ok(f.with_floor_bounds(&floors))
    }

    // Bind all local symbols simultaneously, including quotient witnesses.
    // `params` is sorted.
    pub(crate) fn finish(
        &mut self,
        params: &[Name],
        atoms: Vec<Atom>,
        guard: Formula,
    ) -> Result<Formula> {
        let f = self.apply(0, Formula::all(atoms).conjoin(guard)?)?;
        let locals = f
            .variables()
            .filter(|&x| match x {
                Var::Parameter(name) => params.binary_search(&name).is_err(),
                Var::Temporary(_) => true,
                Var::Input(_) | Var::Output(_) | Var::Local(_) => false,
            })
            .collect::<BTreeSet<_>>();
        f.project(locals)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Binding {
    // A parameter declared by Builder also accepts an ordinary named expression.
    Declared,
    Parameter,
    Local,
}

struct Scope {
    names: BTreeMap<Name, Binding>,
    in_tuple: bool,
    definitions: Definitions,
    atoms: Vec<Atom>,
}

impl Scope {
    fn bind(&mut self, name: Name, role: Binding) -> Result<()> {
        if name == Name::ANONYMOUS {
            return Err(invalid("empty symbol"));
        }
        match self.names.get(&name) {
            Some(Binding::Declared) => {}
            Some(&found) if found != role => {
                return Err(invalid(format!("{name} is both a parameter and a local")));
            }
            Some(_) => {}
            None if role == Binding::Local && !self.in_tuple => {
                return Err(invalid(format!("unbound symbol {name}")));
            }
            None => {
                self.names.insert(name, role);
            }
        }
        Ok(())
    }

    fn tuple(&mut self, side: Side, Tuple(name, axes): Tuple) -> Result<Space> {
        let space = Space::tuple(name, axes.len())?;
        for (x, expr) in side.vars(axes.len()).zip(axes) {
            let value = expr.lower(self)?;
            self.atoms.push(Atom::eq(Affine::variable(x) - value));
        }
        Ok(space)
    }
}

impl Builder {
    pub fn new(params: impl IntoIterator<Item = impl Into<Name>>) -> Result<Self> {
        Self::default().declare(params, Binding::Declared, "empty or duplicate parameter")
    }

    /// Bind guard-only variables existentially for each subsequent piece.
    pub fn exists(&self, names: impl IntoIterator<Item = impl Into<Name>>) -> Result<Self> {
        self.clone().declare(names, Binding::Local, "empty or duplicate witness")
    }

    fn declare(
        mut self,
        names: impl IntoIterator<Item = impl Into<Name>>,
        role: Binding,
        clash: &str,
    ) -> Result<Self> {
        for name in names {
            let name = name.into();
            if name == Name::ANONYMOUS || self.names.insert(name, role).is_some() {
                return Err(invalid(clash));
            }
        }
        Ok(self)
    }

    fn piece<K: Ord>(
        &self,
        tuple: impl FnOnce(&mut Scope) -> Result<K>,
        guards: impl IntoIterator<Item = Predicate>,
    ) -> Result<Union<K>> {
        let mut scope = Scope {
            names: self.names.clone(),
            in_tuple: true,
            definitions: Definitions::default(),
            atoms: Vec::new(),
        };
        let key = tuple(&mut scope)?;
        scope.in_tuple = false;
        let mut guard = Formula::all([]);
        for predicate in guards {
            guard = guard.conjoin(predicate.lower(&mut scope)?)?;
        }
        let parameters: Vec<_> = scope
            .names
            .into_iter()
            .filter_map(|(name, role)| (role != Binding::Local).then_some(name))
            .collect();
        let formula = scope.definitions.finish(&parameters, scope.atoms, guard)?;
        Ok(Union(Pieces::from([(key, formula)]), parameters))
    }

    pub fn set(&self, point: Tuple, guards: impl IntoIterator<Item = Predicate>) -> Result<Set> {
        self.piece(|s| s.tuple(Side::Input, point), guards)
    }

    pub fn relation(
        &self,
        source: Tuple,
        target: Tuple,
        guards: impl IntoIterator<Item = Predicate>,
    ) -> Result<Relation> {
        self.piece(|s| Ok((s.tuple(Side::Input, source)?, s.tuple(Side::Output, target)?)), guards)
    }
}
