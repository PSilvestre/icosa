//! Construct predicates and tuple expressions without generating text.
//! Named variables bind once across both endpoints of a relation.

use super::{Pieces, Point, Relation, Set, Side, Space, Union};
use crate::name::{Var, parameter_word, tuple_word};
use crate::solver::{Atom, Formula, locals};
use crate::{Affine, Int, Name, Result, invalid};
use num_integer::Integer;
use num_traits::Signed;
use serde::de::Error as _;
use serde::{Deserialize, Deserializer, Serialize, Serializer};
use smallvec::{SmallVec, smallvec};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::{self, Debug, Display, Formatter};
use std::ops::{Add, Index, Mul, Neg, Rem, Sub};
use std::sync::Arc;

/// Construct a symbolic domain and dependencies without building text.
///
/// ```
/// use icosa::{Builder, Expr, Problem, Rule, algebra::tuple};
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
///
/// Clones share their terms, so a long sum builds in linear time. Division, minima, maxima and
/// multiples of sums nest at most 128 levels: every use of a deeper expression is an error.
#[derive(Clone)]
pub struct Expr(Arc<Node<Term>>);

/// A Boolean combination of comparisons. Negation and changes between `&` and `|` nest at most
/// 128 levels: every use of a deeper predicate is an error.
#[derive(Clone)]
pub struct Predicate(Arc<Node<Condition>>);

/// An operation and its operands. Operands are shared, and a chain of sums can be as deep as it
/// is long, so no function here recurses into them.
struct Node<O> {
    op: O,
    parts: Parts<O>,
    /// The nesting below this node. A chain of one associative operation is one level.
    depth: usize,
}

/// Most operations have at most two operands.
type Parts<O> = SmallVec<[Arc<Node<O>>; 2]>;

enum Term {
    Parameter(Name),
    Linear(Affine),
    Sum,
    Scale(Int),
    Floor(Int),
    Modulo(Int),
    Minimum,
    Maximum,
}

enum Condition {
    Compare(Expr, Comparison, Expr),
    And,
    Or,
    Not,
}

trait Operation {
    /// Whether an operand is a level of its own.
    fn nests(&self, operand: &Self) -> bool;
}

impl Operation for Term {
    fn nests(&self, operand: &Self) -> bool {
        match self {
            Self::Sum => false,
            Self::Scale(_) => matches!(operand, Self::Sum),
            Self::Minimum => !matches!(operand, Self::Minimum),
            Self::Maximum => !matches!(operand, Self::Maximum),
            _ => true,
        }
    }
}

impl Operation for Condition {
    fn nests(&self, operand: &Self) -> bool {
        !matches!((self, operand), (Self::And, Self::And) | (Self::Or, Self::Or))
    }
}

impl<O: Operation> Node<O> {
    fn new(op: O, parts: Parts<O>) -> Arc<Self> {
        let level = |part: &Arc<Self>| part.depth + usize::from(op.nests(&part.op));
        let depth = parts.iter().map(level).max().unwrap_or(0);
        Arc::new(Self { op, parts, depth })
    }

    /// The operands of a chain of one associative operation, each once, from left to right.
    fn operands(self: &Arc<Self>) -> Vec<&Arc<Self>> {
        let joined = |node: &Arc<Self>| Arc::ptr_eq(node, self) || !self.op.nests(&node.op);
        let mut operands =
            order(self, |node| if joined(node) { node.parts.iter().collect() } else { vec![] });
        operands.retain(|node| !joined(node));
        operands
    }
}

impl<O> Drop for Node<O> {
    fn drop(&mut self) {
        let mut pending = std::mem::take(&mut self.parts);
        while let Some(part) = pending.pop() {
            if let Some(mut node) = Arc::into_inner(part) {
                pending.append(&mut node.parts);
            }
        }
    }
}

/// The distinct nodes that `parts` reaches from `root`, each after its parts.
fn order<'a, O>(
    root: &'a Arc<Node<O>>,
    parts: impl Fn(&'a Arc<Node<O>>) -> Vec<&'a Arc<Node<O>>>,
) -> Vec<&'a Arc<Node<O>>> {
    let mut order = Vec::new();
    let mut seen = BTreeSet::new();
    let mut stack = vec![(root, false)];
    while let Some((node, finished)) = stack.pop() {
        if finished {
            order.push(node);
        } else if seen.insert(Arc::as_ptr(node)) {
            stack.push((node, true));
            stack.extend(parts(node).into_iter().rev().map(|part| (part, false)));
        }
    }
    order
}

/// The values of the nodes that are done.
struct Done<O, T>(BTreeMap<*const Node<O>, T>);

impl<O, T> Index<&Arc<Node<O>>> for Done<O, T> {
    type Output = T;
    fn index(&self, node: &Arc<Node<O>>) -> &T {
        &self.0[&Arc::as_ptr(node)]
    }
}

impl<O: Operation, T> Done<O, T> {
    fn operands(&self, node: &Arc<Node<O>>) -> Vec<&T> {
        node.operands().into_iter().map(|part| &self[part]).collect()
    }
}

/// The value of `root`, from the values of the nodes that `parts` gives. A shared node has one
/// value.
fn fold<'a, O, T>(
    root: &'a Arc<Node<O>>,
    parts: impl Fn(&'a Arc<Node<O>>) -> Vec<&'a Arc<Node<O>>>,
    mut value: impl FnMut(&'a Arc<Node<O>>, &Done<O, T>) -> Result<T>,
) -> Result<T> {
    Definitions::check_nesting(root.depth)?;
    let mut done = Done(BTreeMap::new());
    for node in order(root, parts) {
        let result = value(node, &done)?;
        done.0.insert(Arc::as_ptr(node), result);
    }
    Ok(done.0.remove(&Arc::as_ptr(root)).expect("the root is done last"))
}

/// The multiples whose sum is `root`, from left to right.
fn terms(root: &Arc<Node<Term>>) -> Vec<(Int, &Arc<Node<Term>>)> {
    let sum = |node: &Arc<Node<Term>>| matches!(node.op, Term::Sum);
    let nodes = order(root, |node| if sum(node) { node.parts.iter().collect() } else { vec![] });
    // A node counts once for each path from the root, and every user of a node precedes it here.
    let mut counts = BTreeMap::from([(Arc::as_ptr(root), Int::ONE)]);
    let mut terms = Vec::new();
    for node in nodes.into_iter().rev() {
        let count = counts.remove(&Arc::as_ptr(node)).expect("a node that the root reaches");
        match &node.op {
            Term::Sum => {
                for part in &node.parts {
                    *counts.entry(Arc::as_ptr(part)).or_default() += &count;
                }
            }
            Term::Scale(k) => terms.push((count * k, &node.parts[0])),
            _ => terms.push((count, node)),
        }
    }
    terms.reverse();
    terms
}

fn operands(node: &Arc<Node<Term>>) -> Vec<&Arc<Node<Term>>> {
    match node.op {
        Term::Parameter(_) | Term::Linear(_) => Vec::new(),
        Term::Sum | Term::Scale(_) => terms(node).into_iter().map(|(_, term)| term).collect(),
        Term::Floor(_) | Term::Modulo(_) | Term::Minimum | Term::Maximum => node.operands(),
    }
}

/// The file form of an expression, one level at a time.
#[derive(Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
enum ExprFile<E> {
    Parameter(Name),
    Linear(#[serde(serialize_with = "write_linear", deserialize_with = "read_linear")] Affine),
    Sum(Vec<(Int, E)>),
    Floor(E, #[serde(deserialize_with = "positive")] Int),
    Modulo(E, #[serde(deserialize_with = "positive")] Int),
    Minimum(#[serde(deserialize_with = "nonempty")] Vec<E>),
    Maximum(#[serde(deserialize_with = "nonempty")] Vec<E>),
}

/// The most operands that one text or file repeats a shared graph into.
const WRITTEN: usize = 1 << 20;
/// The nesting of one expression in a file. JSON readers accept 128 levels, and the file around
/// the expression needs some of them.
const FILE_LEVELS: usize = 112;

/// A graph with shared parts can have a text of exponential length.
fn check_text(size: usize) -> Result<()> {
    if size > WRITTEN {
        return Err(invalid("the text of a shared expression is too long"));
    }
    Ok(())
}

/// The operands that the text of an expression repeats.
fn text_size(root: &Arc<Node<Term>>) -> Result<usize> {
    fold(root, operands, |node, done| {
        let parts = operands(node).into_iter().map(|part| done[part]);
        Ok(parts.fold(1, usize::saturating_add))
    })
}

fn file_levels(root: &Arc<Node<Term>>) -> Result<usize> {
    fold(root, operands, |node, done| {
        let own = match node.op {
            Term::Parameter(_) => 1,
            Term::Linear(_) => 4,
            Term::Sum | Term::Scale(_) => 3,
            Term::Floor(_) | Term::Modulo(_) | Term::Minimum | Term::Maximum => 2,
        };
        Ok(own + operands(node).into_iter().map(|part| done[part]).max().unwrap_or(0))
    })
}

impl Serialize for Expr {
    fn serialize<S: Serializer>(&self, out: S) -> std::result::Result<S::Ok, S::Error> {
        let custom = <S::Error as serde::ser::Error>::custom;
        text_size(&self.0).and_then(check_text).map_err(custom)?;
        if file_levels(&self.0).map_err(custom)? > FILE_LEVELS {
            return Err(custom(invalid("expression nesting exceeds the levels of a file")));
        }
        Written(&self.0).serialize(out)
    }
}

/// An expression that fits a file.
struct Written<'a>(&'a Arc<Node<Term>>);

impl Serialize for Written<'_> {
    fn serialize<S: Serializer>(&self, out: S) -> std::result::Result<S::Ok, S::Error> {
        let first = || Written(&self.0.parts[0]);
        let operands = || self.0.operands().into_iter().map(Written).collect();
        let file = match &self.0.op {
            Term::Parameter(name) => ExprFile::Parameter(*name),
            Term::Linear(x) => ExprFile::Linear(x.clone()),
            Term::Sum | Term::Scale(_) => {
                let terms = terms(self.0).into_iter();
                ExprFile::Sum(terms.map(|(k, term)| (k, Written(term))).collect())
            }
            Term::Floor(d) => ExprFile::Floor(first(), d.clone()),
            Term::Modulo(d) => ExprFile::Modulo(first(), d.clone()),
            Term::Minimum => ExprFile::Minimum(operands()),
            Term::Maximum => ExprFile::Maximum(operands()),
        };
        file.serialize(out)
    }
}

impl<'de> Deserialize<'de> for Expr {
    fn deserialize<D: Deserializer<'de>>(input: D) -> std::result::Result<Self, D::Error> {
        Ok(match ExprFile::<Self>::deserialize(input)? {
            ExprFile::Parameter(name) => Self::param(name),
            ExprFile::Linear(x) => x.into(),
            ExprFile::Sum(terms) => {
                Self::node(Term::Sum, terms.into_iter().map(|(k, term)| term.scaled(k)))
            }
            ExprFile::Floor(x, d) => Self::node(Term::Floor(d), [x]),
            ExprFile::Modulo(x, d) => Self::node(Term::Modulo(d), [x]),
            ExprFile::Minimum(parts) => Self::node(Term::Minimum, parts),
            ExprFile::Maximum(parts) => Self::node(Term::Maximum, parts),
        })
    }
}

/// The intercept and the terms of a linear form in name order.
type LinearTerms = (Int, Vec<(Name, Int)>);

fn write_linear<S: Serializer>(
    value: &Affine,
    serializer: S,
) -> std::result::Result<S::Ok, S::Error> {
    let terms = value.iter().map(|(x, k)| match x {
        Var::Parameter(name) => Ok((name, k)),
        _ => Err(serde::ser::Error::custom(format!("invalid symbol {x}"))),
    });
    let terms = terms.collect::<std::result::Result<Vec<_>, S::Error>>()?;
    (value.intercept(), terms).serialize(serializer)
}

fn read_linear<'de, D: Deserializer<'de>>(
    deserializer: D,
) -> std::result::Result<Affine, D::Error> {
    let (constant, terms) = LinearTerms::deserialize(deserializer)?;
    // The anonymous name comes before every other name.
    let mut previous = Name::ANONYMOUS;
    for (name, k) in &terms {
        if *name <= previous || *k == Int::ZERO {
            return Err(D::Error::custom("expected nonzero terms in strict name order"));
        }
        previous = *name;
    }
    let terms = terms.into_iter().map(|(name, k)| (Var::Parameter(name), k));
    Ok(Affine::from_coefficients(constant, terms))
}

fn positive<'de, D: Deserializer<'de>>(deserializer: D) -> std::result::Result<Int, D::Error> {
    let divisor = Int::deserialize(deserializer)?;
    if divisor.is_positive() {
        Ok(divisor)
    } else {
        Err(D::Error::custom("divisor must be positive"))
    }
}

fn nonempty<'de, D: Deserializer<'de>, E: Deserialize<'de>>(
    deserializer: D,
) -> std::result::Result<Vec<E>, D::Error> {
    let operands = Vec::<E>::deserialize(deserializer)?;
    if operands.is_empty() { Err(D::Error::custom("expected an operand")) } else { Ok(operands) }
}

/// Python syntax for messages. The ISL reader does not accept it.
impl Display for Tuple {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        let axes: Vec<_> = self.1.iter().map(ToString::to_string).collect();
        let name = if self.0 == Name::ANONYMOUS { String::new() } else { tuple_word(self.0) };
        write!(f, "{name}[{}]", axes.join(", "))
    }
}

/// Python syntax for messages. The ISL reader does not accept it.
impl Display for Predicate {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        let size = fold(&self.0, Node::operands, |node, done| {
            let own = match &node.op {
                Condition::Compare(x, _, y) => text_size(&x.0)?.saturating_add(text_size(&y.0)?),
                Condition::And | Condition::Or | Condition::Not => 1,
            };
            Ok(done.operands(node).into_iter().fold(own, |sum, part| sum.saturating_add(*part)))
        });
        let write = || {
            fold(&self.0, Node::operands, |node, done: &Done<_, String>| {
                let join = |op: &str| {
                    let parts = done.operands(node).into_iter().map(|part| format!("({part})"));
                    parts.collect::<Vec<_>>().join(op)
                };
                Ok(match &node.op {
                    Condition::Compare(x, test, y) => {
                        let op = match test {
                            Comparison::Lt => "<",
                            Comparison::Le => "<=",
                            Comparison::Eq => "==",
                            Comparison::Ne => "!=",
                            Comparison::Ge => ">=",
                            Comparison::Gt => ">",
                        };
                        format!("{x} {op} {y}")
                    }
                    Condition::And => join(" & "),
                    Condition::Or => join(" | "),
                    Condition::Not => format!("~{}", join("")),
                })
            })
        };
        write_nested(f, size.and_then(check_text).and_then(|()| write()))
    }
}

/// Python syntax for messages. The ISL reader does not accept it.
impl Display for Expr {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        let write = || fold(&self.0, operands, |node, done| Ok(term_text(node, done)));
        let text = text_size(&self.0).and_then(check_text).and_then(|()| write());
        write_nested(f, text.map(|(text, _)| text))
    }
}

/// Write the text, or the reason that there is none.
fn write_nested(f: &mut Formatter<'_>, text: Result<String>) -> fmt::Result {
    match text {
        Ok(text) => f.write_str(&text),
        Err(error) => write!(f, "<{error}>"),
    }
}

impl Debug for Predicate {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        Display::fmt(self, f)
    }
}

impl Debug for Expr {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        Display::fmt(self, f)
    }
}

/// The text of a node, and whether an operator can take it without parentheses.
type TermText = (String, bool);

fn term_text(node: &Arc<Node<Term>>, done: &Done<Term, TermText>) -> TermText {
    let grouped = |part: &Arc<Node<Term>>| match &done[part] {
        (text, true) => text.clone(),
        (text, false) => format!("({text})"),
    };
    let call = |name: &str| {
        let parts = done.operands(node).into_iter().map(|(text, _)| text.as_str());
        (format!("{name}({})", parts.collect::<Vec<_>>().join(", ")), true)
    };
    match &node.op {
        Term::Parameter(name) => (parameter_word(*name), true),
        Term::Linear(x) => {
            let mut text = String::new();
            let word = |x: Var| match x {
                Var::Parameter(name) => parameter_word(name),
                _ => x.to_string(),
            };
            x.write_named(&mut text, word).expect("a string accepts all text");
            let one = match x.terms() {
                [] => true,
                [(_, k)] => *k == Int::ONE && *x.intercept() == Int::ZERO,
                _ => false,
            };
            (text, one)
        }
        Term::Sum | Term::Scale(_) => {
            let terms = terms(node);
            if let [(k, term)] = terms.as_slice()
                && *k == Int::ONE
            {
                return done[*term].clone();
            }
            let mut text = String::new();
            for (k, term) in terms {
                let sign = match (text.is_empty(), k.is_negative()) {
                    (true, false) => "",
                    (true, true) => "-",
                    (false, false) => " + ",
                    (false, true) => " - ",
                };
                text.push_str(sign);
                if k == Int::ONE {
                    text.push_str(&done[term].0);
                } else {
                    if k != -Int::ONE {
                        text.push_str(&k.abs().to_string());
                        text.push_str(" * ");
                    }
                    text.push_str(&grouped(term));
                }
            }
            if text.is_empty() { ("0".to_owned(), true) } else { (text, false) }
        }
        Term::Floor(d) => (format!("{} // {d}", grouped(&node.parts[0])), false),
        Term::Modulo(d) => (format!("{} % {d}", grouped(&node.parts[0])), false),
        Term::Minimum => call("min"),
        Term::Maximum => call("max"),
    }
}

impl Predicate {
    fn compare(x: Expr, test: Comparison, y: Expr) -> Self {
        Self(Node::new(Condition::Compare(x, test, y), SmallVec::new()))
    }

    fn lower(&self, scope: &mut Scope) -> Result<Formula> {
        fold(&self.0, Node::operands, |node, done: &Done<_, Formula>| match &node.op {
            Condition::Compare(x, test, y) => {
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
            Condition::And => {
                Definitions::conjunction(done.operands(node).into_iter().cloned().collect())
            }
            Condition::Or => {
                let mut union = Formula::default();
                for part in done.operands(node) {
                    union.union(part);
                }
                Ok(union)
            }
            Condition::Not => Formula::all([]).minus(&done[&node.parts[0]]),
        })
    }
}

impl std::ops::BitAnd for Predicate {
    type Output = Self;
    fn bitand(self, rhs: Self) -> Self {
        Self(Node::new(Condition::And, smallvec![self.0, rhs.0]))
    }
}
impl std::ops::BitOr for Predicate {
    type Output = Self;
    fn bitor(self, rhs: Self) -> Self {
        Self(Node::new(Condition::Or, smallvec![self.0, rhs.0]))
    }
}
impl std::ops::Not for Predicate {
    type Output = Self;
    fn not(self) -> Self {
        Self(Node::new(Condition::Not, smallvec![self.0]))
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
/// use icosa::{Expr, algebra::{set, tuple}};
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
    fn node(term: Term, parts: impl IntoIterator<Item = Self>) -> Self {
        Self(Node::new(term, parts.into_iter().map(|part| part.0).collect()))
    }

    /// `k` times this expression. Multiples of multiples stay one level.
    fn scaled(self, k: Int) -> Self {
        match &self.0.op {
            Term::Scale(c) => Self(Node::new(Term::Scale(k * c), self.0.parts.clone())),
            _ => Self::node(Term::Scale(k), [self]),
        }
    }

    /// Evaluate with exact integer arithmetic and mathematical floor division.
    pub fn evaluate(&self, values: &crate::Values) -> Result<Int> {
        fold(&self.0, operands, |node, done: &Done<_, Int>| {
            let parts = || done.operands(node).into_iter();
            Ok(match &node.op {
                Term::Parameter(name) => Affine::parameter(*name).evaluate(values)?,
                Term::Linear(x) => x.evaluate(values)?,
                Term::Sum | Term::Scale(_) => {
                    terms(node).into_iter().map(|(k, term)| k * &done[term]).sum::<Int>()
                }
                Term::Minimum => parts().min().expect("an operand").clone(),
                Term::Maximum => parts().max().expect("an operand").clone(),
                Term::Floor(d) | Term::Modulo(d) if !d.is_positive() => {
                    return Err(invalid("divisor must be positive"));
                }
                Term::Floor(d) => done[&node.parts[0]].div_floor(d),
                Term::Modulo(d) => done[&node.parts[0]].mod_floor(d),
            })
        })
    }

    /// A free parameter, even when it occurs only in a predicate.
    pub fn param(name: impl Into<Name>) -> Self {
        Self::node(Term::Parameter(name.into()), [])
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
        Self::node(Term::Floor(divisor.into()), [self])
    }
    #[must_use]
    pub fn min(&self, rhs: impl Into<Self>) -> Self {
        Self::node(Term::Minimum, [self.clone(), rhs.into()])
    }
    #[must_use]
    pub fn max(&self, rhs: impl Into<Self>) -> Self {
        Self::node(Term::Maximum, [self.clone(), rhs.into()])
    }
    pub fn ge(&self, other: impl Into<Self>) -> Predicate {
        Predicate::compare(self.clone(), Comparison::Ge, other.into())
    }
    pub fn gt(&self, other: impl Into<Self>) -> Predicate {
        Predicate::compare(self.clone(), Comparison::Gt, other.into())
    }
    pub fn le(&self, other: impl Into<Self>) -> Predicate {
        Predicate::compare(self.clone(), Comparison::Le, other.into())
    }
    pub fn lt(&self, other: impl Into<Self>) -> Predicate {
        Predicate::compare(self.clone(), Comparison::Lt, other.into())
    }
    pub fn equal(&self, other: impl Into<Self>) -> Predicate {
        Predicate::compare(self.clone(), Comparison::Eq, other.into())
    }
    pub fn different(&self, other: impl Into<Self>) -> Predicate {
        Predicate::compare(self.clone(), Comparison::Ne, other.into())
    }

    fn lower(&self, scope: &mut Scope) -> Result<Affine> {
        fold(&self.0, operands, |node, done: &Done<_, Affine>| {
            let parts = || done.operands(node).into_iter().cloned();
            Ok(match &node.op {
                Term::Parameter(name) => {
                    scope.bind(*name, Binding::Parameter)?;
                    Affine::parameter(*name)
                }
                Term::Linear(x) => {
                    for y in x.variables() {
                        let Var::Parameter(name) = y else {
                            return Err(invalid(format!("invalid symbol {y}")));
                        };
                        scope.bind(name, Binding::Local)?;
                    }
                    x.clone()
                }
                Term::Sum | Term::Scale(_) => {
                    let mut constant = Int::ZERO;
                    let mut coefficients = Vec::new();
                    for (k, term) in terms(node) {
                        let x = &done[term];
                        constant += x.intercept() * &k;
                        coefficients.extend(x.iter().map(|(y, a)| (y, a * &k)));
                    }
                    Affine::from_coefficients(constant, coefficients)
                }
                Term::Minimum => {
                    let least = parts().reduce(|a, b| scope.definitions.minimum(a, b));
                    least.expect("an operand")
                }
                Term::Maximum => {
                    let negated = parts().map(|x| -x);
                    let least = negated.reduce(|a, b| scope.definitions.minimum(a, b));
                    -least.expect("an operand")
                }
                Term::Floor(d) | Term::Modulo(d) => {
                    let x = done[&node.parts[0]].clone();
                    let (quotient, remainder) = scope.definitions.divide(x, d.clone())?;
                    if matches!(node.op, Term::Floor(_)) { quotient } else { remainder }
                }
            })
        })
    }
}

impl From<Affine> for Expr {
    fn from(x: Affine) -> Self {
        Self::node(Term::Linear(x), [])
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
        Self::node(Term::Sum, [self, rhs.into()])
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
        self.scaled(k.into())
    }
}
impl<T: Into<Int>> Rem<T> for Expr {
    type Output = Self;
    fn rem(self, d: T) -> Self {
        Self::node(Term::Modulo(d.into()), [self])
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
    /// The nesting limit that the text and the typed form of an expression share.
    pub(crate) fn check_nesting(depth: usize) -> Result<()> {
        if depth > 128 {
            return Err(invalid("expression nesting exceeds 128 levels"));
        }
        Ok(())
    }

    /// The conjunction of `terms`. A run of single clauses without locals is simplified once.
    pub(crate) fn conjunction(mut terms: Vec<Formula>) -> Result<Formula> {
        if terms.len() == 1 {
            return Ok(terms.remove(0));
        }
        let mut result = None;
        let mut join = |next: Formula| -> Result<()> {
            result = Some(match result.take() {
                Some(known) => Formula::conjoin(known, next)?,
                None => next,
            });
            Ok(())
        };
        let mut run = Vec::new();
        for term in terms {
            if let [row] = term.clauses()
                && locals(row).is_empty()
            {
                run.extend_from_slice(row);
            } else {
                if !run.is_empty() {
                    join(Self::joined(&mut run)?)?;
                }
                join(term)?;
            }
        }
        if !run.is_empty() {
            join(Self::joined(&mut run)?)?;
        }
        Ok(result.unwrap_or_else(|| Formula::all([])))
    }

    fn joined(run: &mut Vec<Atom>) -> Result<Formula> {
        crate::runtime::expansion(run.len())?;
        Ok(Formula::all(run.drain(..)))
    }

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
        let guards = self.constraints.drain(start..).flatten();
        f = Self::conjunction(std::iter::once(f).chain(guards).collect())?;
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
        Self::default().declare(params, Binding::Declared, "parameter")
    }

    /// Bind guard-only variables existentially for each subsequent piece.
    pub fn exists(&self, names: impl IntoIterator<Item = impl Into<Name>>) -> Result<Self> {
        self.clone().declare(names, Binding::Local, "witness")
    }

    fn declare(
        mut self,
        names: impl IntoIterator<Item = impl Into<Name>>,
        role: Binding,
        kind: &str,
    ) -> Result<Self> {
        for name in names {
            let name = name.into();
            if name == Name::ANONYMOUS {
                return Err(invalid(format!("empty {kind}")));
            }
            if self.names.insert(name, role).is_some() {
                return Err(invalid(format!("duplicate {kind} {name}")));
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
        let guards = guards.into_iter().map(|predicate| predicate.lower(&mut scope));
        let guard = Definitions::conjunction(guards.collect::<Result<_>>()?)?;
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
