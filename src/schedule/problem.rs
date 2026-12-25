//! Named rules on a declared domain, and the pairs that a schedule can violate.
mod text;
use crate::algebra::{Scope, Space, witness};
use crate::name::Assignment;
use crate::{Error, Name, Point, Relation, Result, Set, Values, invalid};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::sync::Arc;

#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Kind {
    Before,
    Align,
    Near,
}

#[derive(Clone, Debug, PartialEq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Rule {
    pub(super) name: Name,
    pub(super) kind: Kind,
    pub(super) pairs: Arc<Relation>,
}

impl Rule {
    /// The required order named `dependencies`.
    pub fn dependencies(pairs: Relation) -> Self {
        Self::before("dependencies", pairs)
    }

    pub fn before(name: impl Into<Name>, pairs: Relation) -> Self {
        Self { name: name.into(), kind: Kind::Before, pairs: Arc::new(pairs) }
    }

    pub fn align(name: impl Into<Name>, pairs: Relation) -> Self {
        Self { name: name.into(), kind: Kind::Align, pairs: Arc::new(pairs) }
    }

    pub fn near(name: impl Into<Name>, pairs: Relation) -> Self {
        Self { name: name.into(), kind: Kind::Near, pairs: Arc::new(pairs) }
    }

    /// Every endpoint must be a `known` statement of the domain.
    pub(super) fn check_endpoints(&self, known: impl Fn(&Space) -> bool) -> Result<()> {
        let mut endpoints = self.pairs.pair_views().flat_map(|pair| [pair.source, pair.target]);
        let Some(space) = endpoints.find(|space| !known(space)) else { return Ok(()) };
        let (statement, axes) = (space.name(), space.arity());
        let rule = self.name;
        Err(invalid(format!("unknown endpoint in {rule}: {statement} with {axes} coordinates")))
    }

    pub fn name(&self) -> Name {
        self.name
    }
    pub fn kind(&self) -> Kind {
        self.kind
    }
    pub fn pairs(&self) -> &Relation {
        &self.pairs
    }

    /// One pair allowance spans all selected rules at this binding.
    pub(super) fn take_pairs(
        &self,
        params: &Values,
        remaining: &mut usize,
    ) -> Result<Vec<(Point, Point)>> {
        let pairs = self.pairs.pairs(params, *remaining)?;
        *remaining -= pairs.len();
        Ok(pairs)
    }

    pub(super) fn witness(&self, a: &Space, b: &Space, values: &Assignment) -> DependenceWitness {
        DependenceWitness::sampled(self.name, &self.pairs, witness(a, b, values))
    }
}

/// One pair that a rule requires, with enough information to replay it. An [`OrderWitness`]
/// also says how an order fails the pair.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DependenceWitness {
    pub rule: Name,
    pub before: Point,
    pub after: Point,
    pub parameters: Values,
}

impl DependenceWitness {
    /// A required pair from `before` to `after`.
    pub(super) fn new(rule: Name, (before, after, parameters): (Point, Point, Values)) -> Self {
        Self { rule, before, after, parameters }
    }

    /// A pair that a query sampled from `pairs`. A sampled piece omits the parameters that
    /// only its siblings use. Any value fits those.
    pub(super) fn sampled(rule: Name, pairs: &Relation, pair: (Point, Point, Values)) -> Self {
        let (before, after, parameters) = pair;
        Self::new(rule, (before, after, bound(parameters, pairs.parameters())))
    }

    /// The error of an order that fails this pair.
    pub(super) fn violation(self, reason: OrderFailure) -> Error {
        let Self { rule, before, after, parameters } = self;
        let rule = Some(rule);
        Error::Violation(Box::new(OrderWitness { rule, before, after, parameters, reason }))
    }
}

/// Why a required pair is not in order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OrderFailure {
    /// An end has no time.
    MissingClock,
    /// The later instance has the earlier time, or both ends are one instance.
    Reversed,
    /// The times leave the two instances in either order.
    Unordered,
}

/// A required pair that is out of order at one parameter assignment.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OrderWitness {
    /// The rule that requires the pair. `None` if the query had no named rule.
    pub rule: Option<Name>,
    pub before: Point,
    pub after: Point,
    pub parameters: Values,
    pub reason: OrderFailure,
}

impl fmt::Display for OrderWitness {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let Self { rule, before, after, parameters, .. } = self;
        if let Some(rule) = rule {
            write!(f, "{rule} requires ")?;
        }
        write!(f, "{before} before {after} at {parameters:?}")
    }
}

/// A sample binds only the parameters that its piece reads. Any value suits the others.
pub(super) fn bound(mut sampled: Values, names: &[Name]) -> Values {
    for &name in names {
        sampled.entry(name).or_default();
    }
    sampled
}

/// Clip `rules` to `domain`. Their names must differ from each other and from the `known` rules.
pub(super) fn scoped(
    domain: &Set,
    known: &[Rule],
    rules: impl IntoIterator<Item = Rule>,
) -> Result<Vec<Rule>> {
    let mut rules = rules.into_iter().peekable();
    if rules.peek().is_none() {
        return Ok(Vec::new());
    }
    let mut seen: BTreeSet<Name> = known.iter().map(Rule::name).collect();
    let scope = Scope::new(domain)?;
    let clip = |mut rule: Rule| {
        if rule.name == Name::ANONYMOUS || !seen.insert(rule.name) {
            return Err(invalid(format!("empty or duplicate rule '{}'", rule.name)));
        }
        rule.check_endpoints(|space| scope.contains_space(space))?;
        rule.pairs = Arc::new(scope.restrict(&rule.pairs)?);
        Ok(rule)
    };
    rules.map(clip).collect()
}

/// The rules that every schedule must satisfy.
pub(super) fn required(rules: &[Rule]) -> impl Iterator<Item = &Rule> {
    rules.iter().filter(|rule| rule.kind == Kind::Before)
}

/// Conjoin the domain to pairs that must already lie in it.
pub(super) fn inside(domain: &Set, pairs: &Relation, otherwise: &str) -> Result<Relation> {
    let scoped = pairs.restrict(domain, domain)?;
    if !pairs.is_subset(&scoped)? {
        return Err(invalid(otherwise));
    }
    Ok(scoped)
}

/// The stored form of a [`Problem`].
#[derive(serde::Serialize, serde::Deserialize)]
#[serde(rename = "Problem", deny_unknown_fields)]
struct Stored {
    domain: Set,
    rules: Vec<Rule>,
}

impl From<Problem> for Stored {
    fn from(problem: Problem) -> Self {
        Self { domain: problem.domain().clone(), rules: problem.rules().to_vec() }
    }
}

impl TryFrom<Stored> for Problem {
    type Error = Error;
    fn try_from(stored: Stored) -> Result<Self> {
        Self::new(stored.domain, stored.rules)
    }
}

/// A declared domain and named rules restricted to that domain. A clone shares them.
///
/// ```
/// use icosa::{Problem, Schedule, Solver};
/// let problem: Problem = "domain = { A[i] : 0 <= i < 4 }
///     next = { A[i] -> A[i+1] }".parse()?;
/// let times = problem.solve(&Solver::default())?.map()?;
/// assert!(Schedule::from_map(problem, &times)?.guarantees(&"{ A[0] -> A[3] }".parse()?)?);
/// # Ok::<(), icosa::Error>(())
/// ```
#[derive(Clone, Debug, PartialEq, serde::Serialize, serde::Deserialize)]
#[serde(into = "Stored", try_from = "Stored")]
pub struct Problem(pub(super) Arc<Parts>);

#[derive(Clone, Debug, PartialEq)]
pub(super) struct Parts {
    pub(super) domain: Set,
    pub(super) rules: Vec<Rule>,
    // Positions follow space order, which can differ from name order for wrapped tuples.
    pub(super) ids: BTreeMap<Name, usize>,
}

impl Problem {
    /// One required order, with each pair from the earlier instance to the later one.
    pub fn from_dependencies(domain: Set, dependencies: Relation) -> Result<Self> {
        Self::new(domain, [Rule::dependencies(dependencies)])
    }

    /// Intersect both ends of each rule with the declared domain. A rule on another space is
    /// an error.
    pub fn new(domain: Set, rules: impl IntoIterator<Item = Rule>) -> Result<Self> {
        Self::for_domain(domain)?.with_rules(rules)
    }

    pub(super) fn for_domain(domain: Set) -> Result<Self> {
        let mut ids = BTreeMap::new();
        for (i, space) in domain.spaces().enumerate() {
            if ids.insert(space.name(), i).is_some() {
                return Err(invalid(format!("ambiguous arity for {}", space.name())));
            }
        }
        Ok(Self(Arc::new(Parts { domain, rules: Vec::new(), ids })))
    }

    pub(super) fn with_rules(mut self, rules: impl IntoIterator<Item = Rule>) -> Result<Self> {
        let rules = scoped(self.domain(), self.rules(), rules)?;
        if !rules.is_empty() {
            Arc::make_mut(&mut self.0).rules.extend(rules);
        }
        Ok(self)
    }

    pub fn domain(&self) -> &Set {
        &self.0.domain
    }

    /// Inverse of a statement permutation, indexed by domain position.
    pub(super) fn ranks(&self, order: &[Name]) -> Result<Vec<usize>> {
        let mut ranks = vec![usize::MAX; self.0.ids.len()];
        for (rank, name) in order.iter().enumerate() {
            if let Some(&id) = self.0.ids.get(name) {
                ranks[id] = rank;
            }
        }
        if ranks.len() != order.len() || ranks.contains(&usize::MAX) {
            return Err(invalid("an order needs each statement exactly once"));
        }
        Ok(ranks)
    }

    /// Export one scoped channel for comparison with union-based schedulers.
    /// The individual reasons remain available through `rules`.
    pub fn channel(&self, kind: Kind) -> Relation {
        Relation::union_all(self.rules().iter().filter(|rule| rule.kind == kind).map(Rule::pairs))
    }

    pub fn rules(&self) -> &[Rule] {
        &self.0.rules
    }

    /// Check causality of a supplied strict partial order on this domain.
    /// Supply all transitive pairs. Each original hard rule must hold even
    /// between otherwise unordered events. A missing pair returns a named
    /// [`Error::Violation`], whose `reason` distinguishes a tie from a reversal.
    ///
    /// Causality alone permits an infinite stream ahead of a waiting event.
    /// Check progress separately, holding each parameter valuation fixed.
    ///
    /// ```
    /// use icosa::{Problem, Relation};
    /// let problem: Problem = "domain = { Work[i] : i >= 0; Done[] }
    ///     publish = { Work[0] -> Done[] }".parse()?;
    /// let order: Relation = "{ Work[i] -> Work[j] : 0 <= i < j;
    ///                          Work[i] -> Done[] : i >= 0 }".parse()?;
    /// problem.check_order(&order)?;
    /// let blocked = order.reverse().infinite_fibers()?;
    /// assert!(blocked.is_equal(&"{ Done[] }".parse()?)?);
    /// # Ok::<(), icosa::Error>(())
    /// ```
    pub fn check_order(&self, order: &Relation) -> Result<()> {
        inside(self.domain(), order, "order outside domain")?;
        order.check_strict_order()?;
        for rule in required(self.rules()) {
            if rule.pairs.is_subset(order)? {
                continue;
            }
            let reversed = rule.pairs.intersection(&order.reverse())?.sample()?;
            let missing = reversed.is_none();
            let pair = match reversed {
                Some(pair) => pair,
                None => rule.pairs.difference(order)?.sample()?.unwrap(),
            };
            let tied = missing && pair.0 != pair.1;
            let reason = if tied { OrderFailure::Unordered } else { OrderFailure::Reversed };
            let edge = DependenceWitness::sampled(rule.name, &rule.pairs, pair);
            return Err(edge.violation(reason));
        }
        Ok(())
    }
}
