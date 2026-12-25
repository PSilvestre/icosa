//! Exact existential elimination over disjunctions of integer conjunctions.
//! No operation enumerates residues. A variable that no exact rule removes stays as a local.
mod affine;
mod components;
pub(crate) use components::components;
pub(crate) mod count;
mod coverage;
mod definitions;
use definitions::share_witnesses;
pub(crate) use definitions::{definitions, known, witnesses};
mod difference;
mod endpoints;
mod envelope;
mod hull;
mod linear;
pub(crate) use linear::lower;
mod piece;
pub use piece::{Condition, Floor, Index, Piece};
mod reduce;
use crate::name::{Assignment, Var};
use crate::{Error, Int, LimitReason, Result};
pub use affine::Affine;
pub(crate) use difference::Network;
use num_integer::Integer;
use num_traits::{One, Signed, Zero};
pub(crate) use reduce::reduce;
use std::collections::{BTreeMap, BTreeSet};

const MAX_PIECES: usize = 65_536;
pub(crate) type Clause = Vec<Atom>;

pub(crate) fn locals(row: &[Atom]) -> BTreeSet<Var> {
    row.iter().flat_map(|a| a.0.variables()).filter(|x| x.is_local()).collect()
}

fn quantified(row: &[Atom]) -> bool {
    row.iter().any(Atom::quantified)
}

fn implies(row: &[Atom], guard: &[Atom]) -> bool {
    // Both clauses are sorted. A tighter parallel lower bound suffices.
    let mut atoms = row.iter();
    guard.len() <= row.len() && guard.iter().all(|a| atoms.any(|b| b.implies(a)))
}

/// Test an integer expression against zero.
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum Test {
    Nonnegative,
    Equal,
    Unequal,
    /// Positive modulus. True requires divisibility, false excludes it.
    Divisible(Int, bool),
}

impl Test {
    /// Whether the value `n` passes the test.
    pub(crate) fn holds(&self, n: &Int) -> bool {
        match self {
            Test::Nonnegative => !n.is_negative(),
            Test::Equal => n.is_zero(),
            Test::Unequal => !n.is_zero(),
            Test::Divisible(d, yes) => n.is_multiple_of(d) == *yes,
        }
    }
}

/// The first index after every index of `vars` that `index` selects.
fn next_index(vars: impl Iterator<Item = Var>, index: fn(Var) -> Option<u32>) -> u32 {
    vars.filter_map(index).max().map_or(0, |i| i + 1)
}

fn local_index(x: Var) -> Option<u32> {
    if let Var::Local(i) = x { Some(i) } else { None }
}

fn temporary_index(x: Var) -> Option<u32> {
    if let Var::Temporary(i) = x { Some(i) } else { None }
}

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub(crate) struct Atom(pub(crate) Affine, pub(crate) Test);

impl Atom {
    pub(crate) fn remainder_bounds(r: Affine, d: Int) -> [Self; 2] {
        [Self::ge(r.clone()), Self::ge(Affine::constant(d - 1) - r)]
    }

    pub(crate) fn ge(expr: Affine) -> Self {
        Self(expr, Test::Nonnegative)
    }
    pub(crate) fn eq(expr: Affine) -> Self {
        Self(expr, Test::Equal)
    }
    pub(crate) fn ne(expr: Affine) -> Self {
        Self(expr, Test::Unequal)
    }

    fn implies(&self, other: &Self) -> bool {
        self.1 == other.1
            && self.0.terms() == other.0.terms()
            && (self.0.intercept() == other.0.intercept()
                || (self.1 == Test::Nonnegative && self.0.intercept() < other.0.intercept()))
    }

    fn quantified(&self) -> bool {
        self.0.variables().any(Var::is_local)
    }

    // Divide by the gcd of the variable coefficients. Rounding down is
    // exact for integer lower bounds. Other tests require a zero remainder.
    fn normalize(&mut self) {
        let Self(expr, test) = self;
        let d = match test {
            Test::Divisible(d, _) => {
                // Keep residues centered so a large multiple of the period
                // never introduces a spurious dependency during elimination.
                let period = d.clone();
                expr.reduce_mod(&period, true);
                period
            }
            _ => Int::zero(),
        };
        // A unit coefficient already proves the row primitive.
        if expr.iter().any(|(_, a)| a.abs().is_one()) {
            return;
        }
        let gcd = expr.iter().fold(d, |g, (_, a)| g.gcd(a));
        if gcd <= Int::one() {
            return;
        }
        if *test != Test::Nonnegative && !expr.intercept().is_multiple_of(&gcd) {
            expr.clear_terms();
            return;
        }
        expr.divide_floor(&gcd);
        if let Test::Divisible(d, _) = test {
            *d /= gcd;
            if d.is_one() {
                expr.clear_terms();
            }
        }
    }

    // Excluding an endpoint tightens its integer bound. Accumulating one
    // disequality per excluded point can make even an interval exponential.
    fn negate_under(&self, prefix: &[Self]) -> Self {
        if let Self(expr, Test::Equal) = self {
            for side in [expr.clone(), -expr.clone()] {
                if prefix.contains(&Self::ge(side.clone())) {
                    return Self::ge(side - Affine::constant(1));
                }
            }
        }
        // A congruent remainder in [0, d) is zero or at least one.
        let Self(expr, Test::Divisible(d, required)) = self else { return self.clone().negate() };
        for Self(r, test) in prefix {
            if *test != Test::Nonnegative || !(r.intercept() - expr.intercept()).is_multiple_of(d) {
                continue;
            }
            let diff = r.clone() - expr.clone();
            if diff.iter().all(|(_, c)| c.is_multiple_of(d))
                && prefix.contains(&Self::ge(Affine::constant(d - 1) - r.clone()))
            {
                return if *required {
                    Self::ge(r.clone() - Affine::constant(1))
                } else {
                    Self::eq(r.clone())
                };
            }
        }
        self.clone().negate()
    }

    fn negate(self) -> Self {
        match self.1 {
            Test::Nonnegative => Self::ge(-self.0 - Affine::constant(1)),
            Test::Equal => Self::ne(self.0),
            Test::Unequal => Self::eq(self.0),
            Test::Divisible(d, yes) => Self(self.0, Test::Divisible(d, !yes)),
        }
    }

    // Substitute x = numerator / denominator, keeping the divisor positive.
    fn substitute(&self, x: Var, numerator: &Affine, denominator: &Int) -> Self {
        let Some((a, rest)) = self.0.split_term(x) else { return self.clone() };
        let test = match &self.1 {
            Test::Divisible(d, yes) => Test::Divisible(d * denominator, *yes),
            other => other.clone(),
        };
        Self(rest * denominator.clone() + numerator.clone() * a, test)
    }
}

fn contradictory(row: &[Atom]) -> bool {
    // Equalities, disequalities and complementary residue tests have the
    // same expression and adjacent test tags in the sorted clause.
    let opposed = row.windows(2).any(|w| match (&w[0].1, &w[1].1) {
        (Test::Equal, Test::Unequal) => w[0].0 == w[1].0,
        (Test::Divisible(d, false), Test::Divisible(e, true)) => d == e && w[0].0 == w[1].0,
        _ => false,
    });
    opposed || incompatible_bounds(row) || unequal_but_fixed(row)
}

// A disequality also fails when an equality states its negation, or when the values that
// unit equalities fix make it zero. Subtracting an identity from an order that equates the
// same coordinates leaves such clauses; without this check they stay as empty pieces and
// multiply through every later intersection.
fn unequal_but_fixed(row: &[Atom]) -> bool {
    let unequal: Vec<&Affine> = row.iter().filter(|a| a.1 == Test::Unequal).map(|a| &a.0).collect();
    if unequal.is_empty() {
        return false;
    }
    let equal: Vec<&Affine> = row.iter().filter(|a| a.1 == Test::Equal).map(|a| &a.0).collect();
    let mut fixed = BTreeMap::new();
    for expr in &equal {
        if let Some((x, root, _)) = expr.unit_root() {
            fixed.insert(x, root);
        }
    }
    let negation = |e: &Affine, f: &Affine| e.bound_width(f).is_some_and(|width| width.is_zero());
    // The value is known only when the equalities fix every variable.
    let fixed_value = |e: &Affine| {
        e.iter().try_fold(e.intercept().clone(), |sum, (x, a)| Some(sum + a * fixed.get(&x)?))
    };
    unequal.iter().any(|&expr| {
        equal.iter().any(|&e| negation(e, expr)) || fixed_value(expr).is_some_and(|n| n.is_zero())
    })
}

// Within a group L + c >= 0 the smallest constant gives the strongest
// lower bound. A later equality with a larger constant violates it.
// Search the opposite group just once, skipping holes and residue tests.
fn incompatible_bounds(row: &[Atom]) -> bool {
    let bound = |atom: &&Atom| matches!(atom.1, Test::Nonnegative | Test::Equal);
    let mut previous: Option<&Affine> = None;
    for Atom(a, test) in row.iter().filter(bound) {
        if let Some(first) = previous
            && first.terms() == a.terms()
        {
            if *test == Test::Equal && first.intercept() < a.intercept() {
                return true;
            }
            continue;
        }
        previous = Some(a);
        if a.terms().first().is_none_or(|(_, c)| c.is_negative()) {
            continue;
        }
        let opposite = |Atom(b, _): &Atom| b.cmp_opposite(a);
        let i = row.partition_point(|b| opposite(b).is_lt());
        let mut group = row[i..].iter().take_while(|b| opposite(b).is_eq());
        if let Some(Atom(b, _)) = group.find(bound)
            && b.intercept() < &-a.intercept()
        {
            return true;
        }
    }
    false
}

fn simplify(mut row: Clause) -> Option<Clause> {
    for atom in &mut row {
        atom.normalize();
        if let Some(n) = atom.0.value()
            && !atom.1.holds(n)
        {
            return None;
        }
    }
    row.retain(|a| a.0.value().is_none());
    row.sort_unstable();
    // The first of two parallel lower bounds is the tighter one.
    row.dedup_by(|a, b| b.implies(a));
    (!contradictory(&row)).then_some(row)
}

/// `row` with `value` in place of `x`. `None` when the result is empty.
fn substitute(row: &[Atom], x: Var, value: &Affine) -> Option<Clause> {
    simplify(row.iter().map(|atom| atom.substitute(x, value, &Int::ONE)).collect())
}

fn rename(row: &[Atom], f: impl Fn(Var) -> Var) -> Clause {
    row.iter().map(|Atom(expr, test)| Atom(expr.rename(&f), test.clone())).collect()
}

/// A disjunction of clauses. A local variable has the scope of its clause.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub(crate) struct Formula(Vec<Clause>);

impl Formula {
    pub(crate) fn clauses(&self) -> &[Clause] {
        &self.0
    }
    pub(crate) fn all(atoms: impl IntoIterator<Item = Atom>) -> Self {
        Self(simplify(atoms.into_iter().collect()).into_iter().collect())
    }

    pub(crate) fn push_clause(&mut self, row: Clause) {
        self.0.extend(simplify(row));
    }

    pub(crate) fn union(&mut self, other: &Self) {
        self.0.extend_from_slice(&other.0);
    }

    pub(crate) fn append(&mut self, mut other: Self) {
        if self.0.is_empty() {
            *self = other;
        } else {
            self.0.append(&mut other.0);
        }
    }

    // The reader consumes each partial conjunction. Reuse its row when
    // there is no disjunction or independent local scope to distribute.
    pub(crate) fn conjoin(mut self, mut other: Self) -> Result<Self> {
        // A true guard leaves even a union intact. Keep the same piece
        // limit and ordering without rebuilding each normalized clause.
        if matches!(self.0.as_slice(), [row] if row.is_empty()) {
            check_size(1, other.0.len())?;
            return Ok(other.ordered());
        }
        if matches!(other.0.as_slice(), [row] if row.is_empty()) {
            check_size(self.0.len(), 1)?;
            return Ok(self.ordered());
        }
        if self.0.len() != 1 || other.0.len() != 1 || (other.has_locals() && self.has_locals()) {
            return self.and(&other);
        }
        crate::runtime::expansion(self.0[0].len() + other.0[0].len())?;
        self.0[0].append(&mut other.0[0]);
        Ok(Self::all(self.0.pop().unwrap()))
    }

    pub(crate) fn and(&self, other: &Self) -> Result<Self> {
        // Identical subtrees need one witness, even when they retain floors.
        if self.0 == other.0 {
            return Ok(self.clone());
        }
        check_size(self.0.len(), other.0.len())?;
        charge_product(&self.0, &other.0)?;
        let mut result = Self::default();
        let renamed = self.independent_locals(other);
        let scoped = renamed.is_some();
        let other = renamed.as_ref().unwrap_or(other);
        for left in &self.0 {
            for right in &other.0 {
                let row = left.iter().chain(right).cloned().collect();
                if let Some(row) = simplify(if scoped { share_witnesses(row) } else { row }) {
                    result.0.push(row);
                }
            }
        }
        Ok(result.ordered())
    }

    pub(crate) fn ordered(mut self) -> Self {
        self.0.sort_unstable();
        self.0.dedup();
        self
    }

    /// The parts of `prefix` outside `row`, and the part inside. Any locals in `row` must
    /// already have total, unique definitions in `prefix`.
    fn split_clause(prefix: Clause, row: &Clause) -> Result<(Vec<Clause>, Option<Clause>)> {
        match difference::intersects(&prefix, row) {
            Some(false) => Ok((vec![prefix], None)),
            met => Self::cut(prefix, row, met.is_some()),
        }
    }

    // Split by the first failed test. `meets` states that the clauses are known to share a point.
    fn cut(mut prefix: Clause, row: &Clause, meets: bool) -> Result<(Vec<Clause>, Option<Clause>)> {
        let overlap = if meets {
            crate::runtime::charge(crate::Work::Sample, 1)?;
            true
        } else {
            Self::all(prefix.iter().chain(row).cloned()).feasible()?
        };
        if !overlap {
            return Ok((vec![prefix], None));
        }
        // Cut along individual axes before coupled faces so that the first
        // fragments do not inherit bounds on unrelated coordinates.
        let coupled = |a: &&Atom| {
            a.0.variables().filter(|x| !matches!(x, Var::Parameter(_))).nth(1).is_some()
        };
        let mut outside = vec![];
        for atom in row.iter().filter(|a| !coupled(a)).chain(row.iter().filter(coupled)) {
            if prefix.contains(atom) {
                continue;
            }
            let negated = atom.negate_under(&prefix);
            let piece = Self::all(prefix.iter().cloned().chain([negated]));
            if piece.feasible()? {
                outside.extend(piece.0);
                prefix.push(atom.clone());
            }
        }
        Ok((outside, Some(prefix)))
    }

    pub(crate) fn replace(&self, f: impl Fn(Var) -> Affine) -> Self {
        self.map_affines(|expr| expr.replace(&f))
    }

    /// Rename each variable. Two variables with one new name add their coefficients.
    pub(crate) fn rename(&self, f: impl Fn(Var) -> Var) -> Self {
        self.map_affines(|expr| expr.rename(&f))
    }

    /// Put `value` in place of `x`.
    pub(crate) fn substitute(&self, x: Var, value: &Affine) -> Self {
        Self(self.0.iter().filter_map(|row| substitute(row, x, value)).collect())
    }

    // A translation leaves every normal unchanged. Only the constants change.
    pub(crate) fn translate<'a>(&self, shift: impl Fn(Var) -> Option<&'a Int>) -> Self {
        self.map_affines(|expr| {
            let mut result = expr.clone();
            result.shift(expr.iter().filter_map(|(x, a)| Some(a * shift(x)?)).sum());
            result
        })
    }

    fn map_affines(&self, f: impl Fn(&Affine) -> Affine) -> Self {
        Self(self.0.iter().filter_map(|row| map_clause(row, &f)).collect())
    }

    pub(crate) fn variables(&self) -> impl Iterator<Item = Var> + '_ {
        self.0.iter().flatten().flat_map(|a| a.0.variables())
    }

    pub(crate) fn names(&self) -> BTreeSet<Var> {
        self.variables().collect()
    }

    fn has_locals(&self) -> bool {
        self.variables().any(Var::is_local)
    }

    /// Exact, and never with more clauses. A variable that cannot go becomes a local.
    pub(crate) fn project(mut self, vars: impl IntoIterator<Item = Var>) -> Result<Self> {
        for x in vars {
            let rows = self.0.into_iter().filter_map(|row| project_variable(row, x).transpose());
            self = Self(rows.collect::<Result<_>>()?).ordered();
        }
        Ok(self.substitute_pinned())
    }

    // Locals on opposite sides have independent existential scopes.
    fn independent_locals(&self, other: &Self) -> Option<Self> {
        if !other.has_locals() || !self.has_locals() {
            return None;
        }
        let offset = next_index(self.variables(), local_index);
        Some(other.rename(|x| match x {
            Var::Local(i) => Var::Local(i + offset),
            x => x,
        }))
    }

    fn first_intersection<T>(
        &self,
        other: &Self,
        mut probe: impl FnMut(&Clause, &Clause) -> Result<Option<T>>,
    ) -> Result<Option<T>> {
        let renamed = self.independent_locals(other);
        let other = renamed.as_ref().unwrap_or(other);
        if self.0.len().saturating_mul(other.0.len()) > MAX_PIECES {
            return coverage::indexed_intersection(&self.0, &other.0, probe);
        }
        for left in &self.0 {
            for right in &other.0 {
                if let Some(hit) = probe(left, right)? {
                    return Ok(Some(hit));
                }
            }
        }
        Ok(None)
    }

    // A Boolean query needs no assignment for the variables in this
    // clause, nor default values for those used only by other clauses.
    pub(crate) fn feasible(&self) -> Result<bool> {
        for row in &self.0 {
            if joint_feasible(row, &[])? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    pub(crate) fn intersects(&self, other: &Self) -> Result<bool> {
        if self == other {
            return self.feasible();
        }
        let hit = self.first_intersection(other, |a, b| Ok(joint_feasible(a, b)?.then_some(())))?;
        Ok(hit.is_some())
    }

    // Stop at a single feasible pair. Unmentioned coordinates can be zero.
    pub(crate) fn intersection_sample(&self, other: &Self) -> Result<Option<Assignment>> {
        if self == other {
            return self.sample();
        }
        self.first_intersection(other, |left, right| {
            crate::runtime::charge(crate::Work::Sample, 1)?;
            if difference::intersects(left, right) == Some(false) {
                return Ok(None);
            }
            let Some(row) = simplify(left.iter().chain(right).cloned().collect()) else {
                return Ok(None);
            };
            sample_row(&row)
        })
    }

    pub(crate) fn sample(&self) -> Result<Option<Assignment>> {
        for row in &self.0 {
            crate::runtime::charge(crate::Work::Sample, 1)?;
            if let Some(mut values) = sample_row(row)? {
                for name in self.names() {
                    values.entry(name).or_default();
                }
                return Ok(Some(values));
            }
        }
        Ok(None)
    }

    /// The exact extrema of `expr` over the integer points, for all values of the
    /// parameters and locals. `None` when there is no point. Every path must attain
    /// each finite end at an integer point. `PreparedComparison` rejects on unequal
    /// ranges, so a rational or otherwise relaxed end would separate equal sets.
    pub(crate) fn image_bounds(&self, expr: &Affine) -> Result<Option<Bounds>> {
        crate::runtime::charge(crate::Work::Distance, 1)?;
        let mut visits = crate::runtime::Traversal::default();
        for row in &self.0 {
            visits.add(row.len().max(1))?;
        }
        difference::bounds(&self.0, expr).or_else(|_| self.linear_bounds(expr))
    }

    /// Test a coordinate directly when no other variable needs a witness.
    pub(crate) fn univariate_test(&self, x: Var) -> Option<impl Fn(&Int) -> bool> {
        if self.variables().any(|v| v != x) {
            return None;
        }
        Some(move |value: &Int| {
            self.0.iter().any(|row| {
                row.iter().all(|atom| {
                    let f = &atom.0;
                    match f.coefficient(x) {
                        Some(a) => atom.1.holds(&(a * value + f.intercept())),
                        None => atom.1.holds(f.intercept()),
                    }
                })
            })
        })
    }
}

#[derive(Clone)]
pub(crate) struct Bounds {
    pub(crate) min: Option<Int>,
    pub(crate) max: Option<Int>,
}

impl Bounds {
    fn include(out: &mut Option<Self>, lo: Option<Int>, hi: Option<Int>) {
        *out = Some(match out.take() {
            None => Self { min: lo, max: hi },
            Some(b) => Self {
                min: b.min.zip(lo).map(|(a, b)| a.min(b)),
                max: b.max.zip(hi).map(|(a, b)| a.max(b)),
            },
        });
    }
}

// Every clause is copied once per partner before simplification can prune it.
pub(crate) fn charge_product(left: &[Clause], right: &[Clause]) -> Result<()> {
    let copies = |rows: &[Clause], n| rows.iter().map(Vec::len).sum::<usize>().saturating_mul(n);
    crate::runtime::expansion(copies(left, right.len()).saturating_add(copies(right, left.len())))
}

pub(crate) fn check_size(a: usize, b: usize) -> Result<()> {
    if a.saturating_mul(b) > MAX_PIECES {
        return Err(Error::Limit(LimitReason::PresburgerExpansion));
    }
    Ok(())
}

fn joint_feasible(left: &Clause, right: &[Atom]) -> Result<bool> {
    crate::runtime::charge(crate::Work::Sample, 1)?;
    if let Some(hit) = difference::intersects(left, right) {
        return Ok(hit);
    }
    let row = simplify(left.iter().chain(right).cloned().collect());
    Ok(row.map_or(Ok(None), |row| reduced_sample(&row))?.is_some())
}

/// The fixed caps of products and searches that leave a proof undecided.
const PROOF_CAPS: &[LimitReason] = &[
    LimitReason::PresburgerExpansion,
    LimitReason::ParametricSimplex,
    LimitReason::ParametricCuts,
    LimitReason::SimplexPivots,
    LimitReason::IntegerBranches,
    LimitReason::IntegerImprovements,
    LimitReason::ExtremeRays,
];

// An optional proof may be inconclusive. Resource limits imposed by the
// caller, cancellation and invalid inputs still fail the operation.
pub(crate) fn optional_proof<T>(result: Result<Option<T>>) -> Result<Option<T>> {
    match result {
        Err(Error::Unsupported(_)) => Ok(None),
        Err(error) if error.hit_cap(PROOF_CAPS) => Ok(None),
        other => other,
    }
}

// A false constant drops its clause before the other tests change.
fn map_clause(row: &[Atom], f: impl Fn(&Affine) -> Affine) -> Option<Clause> {
    let mut tests = Vec::with_capacity(row.len());
    for Atom(expr, test) in row {
        let form = f(expr);
        if form.value().is_some_and(|n| !test.holds(n)) {
            return None;
        }
        tests.push(Atom(form, test.clone()));
    }
    simplify(tests)
}

/// Ask the difference graph first.
fn sample_row(row: &Clause) -> Result<Option<Assignment>> {
    difference::sample(row).or_else(|_| reduced_sample(row))
}

/// A point of a clause that the difference graph cannot decide as it stands. The graph decides
/// more clauses without the variables that an equality gives a value, and the integer program
/// has fewer columns.
fn reduced_sample(row: &Clause) -> Result<Option<Assignment>> {
    let equal = row.iter().filter(|atom| atom.1 == Test::Equal);
    let values = definitions::pinned(row, equal.flat_map(|atom| atom.0.variables()).collect());
    if values.is_empty() {
        return linear::sample(row);
    }
    let replace = known(&values);
    let Some(rest) = map_clause(row, |form| form.replace(&replace)) else { return Ok(None) };
    let found = difference::sample(&rest).or_else(|_| linear::sample(&rest))?;
    found.map(|point| complete(point, &values)).transpose()
}

/// `point` with the variables of `values`. A free variable that it lacks is zero.
fn complete(mut point: Assignment, values: &BTreeMap<Var, Affine>) -> Result<Assignment> {
    for x in values.values().flat_map(Affine::variables) {
        point.entry(x).or_default();
    }
    let pinned = values.iter().map(|(&x, value)| Ok((x, value.evaluate_at(&point)?)));
    let pinned: Vec<_> = pinned.collect::<Result<_>>()?;
    point.extend(pinned);
    Ok(point)
}

/// Solves `a*x + r = 0` in a clause: the clause without `x`, with `a | r`, then `r` and the
/// positive `a`, so that `x = -r/a`. `None`: the clause is empty.
fn solve_equality(row: &Clause, x: Var) -> Result<Option<(Clause, Affine, Int)>> {
    crate::runtime::charge(crate::Work::Elimination, 1)?;
    // A unit pivot adds no divisibility test. A sparse one limits the growth of the others.
    let pivots = row.iter().filter(|a| a.1 == Test::Equal && a.0.contains(x));
    let Some(Atom(expr, _)) =
        pivots.min_by_key(|a| (a.0.coefficient(x).map(Signed::abs), a.0.terms().len()))
    else {
        return Err(crate::invalid("expected an equality on the variable"));
    };
    let (a, rest) = expr.split(x);
    let (r, a) = (rest * a.signum(), a.abs());
    let numerator = -r.clone();
    let mut solved: Clause = row.iter().map(|atom| atom.substitute(x, &numerator, &a)).collect();
    if !a.is_one() {
        solved.push(Atom(r.clone(), Test::Divisible(a.clone(), true)));
    }
    Ok(simplify(solved).map(|row| (row, r, a)))
}

/// The clause without the free variable `x`: by an equality, by exact Fourier-Motzkin on the
/// lattice of `x`, or as a new local. `None`: the clause is empty.
fn project_variable(row: Clause, x: Var) -> Result<Option<Clause>> {
    if !row.iter().any(|a| a.0.contains(x)) {
        return Ok(Some(row));
    }
    if row.iter().any(|a| a.1 == Test::Equal && a.0.contains(x)) {
        return Ok(solve_equality(&row, x)?.map(|(row, ..)| row));
    }
    let Some((scaled, _)) = envelope::rescale(&row, x) else { return Ok(None) };
    if let Some(projected) = envelope::eliminate(&scaled, x, true)? {
        return Ok(simplify(projected));
    }
    let fresh = Var::Local(next_index(row.iter().flat_map(|a| a.0.variables()), local_index));
    Ok(simplify(rename(&row, |v| if v == x { fresh } else { v })))
}
