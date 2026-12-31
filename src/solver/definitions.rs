//! A triangular sequence of equalities and floor bounds supplies at most one
//! witness for each input. Keep the residual tests as the domain guard.
//! Locals without such a sequence become floors by a search for their domain.
use super::linear::{mirror, regions, split_exclusions};
use super::{Affine, Atom, Clause, Condition, Floor, Formula, MAX_PIECES, Piece, Test, check_size};
use super::{
    implies, locals, next_index, quantified, rename, simplify, substitute, temporary_index,
};
use crate::name::Var;
use crate::{Cap, Error, Int, Result};
use num_integer::Integer;
use num_traits::{One, Signed};
use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};

pub(crate) type Definition = (Var, Affine, Int);

/// The numerator and the divisor of a floor.
type FloorKey = (Affine, Int);

/// Atoms fixing their only unknown by an equality or a window of opposite bounds.
/// With a target, treat it as unknown and consider only its definitions.
fn fixed_values<'a>(
    row: &'a [Atom],
    target: Option<Var>,
    unknown: &BTreeSet<Var>,
) -> impl Iterator<Item = (Var, &'a Affine)> {
    row.iter().filter_map(move |Atom(expr, test)| {
        let mut terms = expr.iter().filter(|&(v, _)| target == Some(v) || unknown.contains(&v));
        let (x, a) = terms.next()?;
        if target.is_some_and(|v| v != x) || terms.next().is_some() {
            return None;
        }
        if *test == Test::Equal {
            return Some((x, expr));
        }
        if *test != Test::Nonnegative || !a.is_negative() {
            return None;
        }
        // 0 <= numerator - d*x <= k < d forces floor(numerator/d),
        // including when the residue guard is stricter than a full period.
        let d = -a;
        let window = row.iter().any(|Atom(f, test)| {
            *test == Test::Nonnegative && f.bound_width(expr).is_some_and(|width| width < d)
        });
        window.then_some((x, expr))
    })
}

fn floor((x, expr): (Var, &Affine)) -> FloorKey {
    let (a, rest) = expr.split_term(x).unwrap();
    (if a.is_negative() { rest } else { -rest }, a.abs())
}

fn definition(row: &[Atom], var: Var, unknown: &BTreeSet<Var>) -> Option<FloorKey> {
    fixed_values(row, Some(var), unknown).next().map(floor)
}

// A coordinate can be unique only on its lattice. Solve for the new
// indices first, then undo each change of coordinates in reverse order.
pub(crate) fn definitions(row: &Clause, unknown: BTreeSet<Var>) -> Option<Vec<Definition>> {
    if let Some(direct) = triangular(row, unknown.clone()) {
        return Some(direct);
    }
    let mut scaled = Cow::Borrowed(row);
    let mut restore = vec![];
    for &x in &unknown {
        if let (Cow::Owned(next), Some(expr)) = super::envelope::rescale(&scaled, x)? {
            scaled = Cow::Owned(next);
            restore.push((x, expr, Int::one()));
        }
    }
    if restore.is_empty() {
        return None;
    }
    let mut steps = triangular(&scaled, unknown)?;
    steps.extend(restore.into_iter().rev());
    Some(steps)
}

// A retained existential may still support later floor definitions.
// Callers requiring a unique extension stop at the first missing definition.
pub(crate) fn witnesses(
    row: &[Atom],
    mut unknown: BTreeSet<Var>,
) -> impl Iterator<Item = (Var, Option<(Affine, Int)>)> {
    std::iter::from_fn(move || {
        let first = *unknown.first()?;
        let next = fixed_values(row, None, &unknown).min_by_key(|&(x, _)| x);
        let x = next.map_or(first, |(x, _)| x);
        unknown.remove(&x);
        Some((x, next.map(floor)))
    })
}

pub(super) fn triangular(row: &[Atom], unknown: BTreeSet<Var>) -> Option<Vec<Definition>> {
    witnesses(row, unknown).map(|(x, def)| def.map(|(num, d)| (x, num, d))).collect()
}

/// The variables of `unknown` that `row` fixes to an affine form, by an equality or by two
/// opposite bounds with a unit coefficient. A form can use the variables that stay free.
pub(super) fn pinned(row: &[Atom], unknown: BTreeSet<Var>) -> BTreeMap<Var, Affine> {
    let mut forms = BTreeMap::<Var, Affine>::new();
    for (x, definition) in witnesses(row, unknown) {
        if let Some((numerator, divisor)) = definition
            && divisor.is_one()
        {
            let form = numerator.replace(&known(&forms));
            forms.insert(x, form);
        }
    }
    forms
}

/// Each variable as its form in `forms`, or else as itself.
pub(crate) fn known(forms: &BTreeMap<Var, Affine>) -> impl Fn(Var) -> Affine {
    move |x| forms.get(&x).cloned().unwrap_or_else(|| Affine::variable(x))
}

/// The atoms of `row` without locals, then the others in groups. No two groups share a local,
/// so each group is an independent condition on the other variables.
pub(super) fn local_groups(row: Clause) -> (Clause, Vec<(BTreeSet<Var>, Clause)>) {
    let mut groups: Vec<(BTreeSet<Var>, Clause)> = vec![];
    let mut shared = vec![];
    for atom in row {
        let mut names = locals(std::slice::from_ref(&atom));
        if names.is_empty() {
            shared.push(atom);
            continue;
        }
        let mut atoms = vec![atom];
        let (joined, rest): (Vec<_>, Vec<_>) =
            groups.into_iter().partition(|(known, _)| !known.is_disjoint(&names));
        for (known, members) in joined {
            names.extend(known);
            atoms.extend(members);
        }
        groups = rest;
        groups.push((names, atoms));
    }
    (shared, groups)
}

// When one group of locals implies another under a common numbering of their locals, its
// witness also serves the other, which then goes.
pub(super) fn share_witnesses(row: Clause) -> Clause {
    let (mut shared, groups) = local_groups(row);
    let numbered: Vec<Option<Clause>> = groups
        .iter()
        .map(|(names, atoms)| {
            let slots: BTreeMap<_, _> =
                names.iter().zip(0..).map(|(&x, i)| (x, Var::Local(i))).collect();
            simplify(rename(atoms, |x| slots.get(&x).copied().unwrap_or(x)))
        })
        .collect();
    let mut kept = vec![true; groups.len()];
    for (i, weak) in numbered.iter().enumerate() {
        let Some(weak) = weak else { continue };
        kept[i] = !numbered.iter().enumerate().any(|(j, strong)| {
            let Some(strong) = strong else { return false };
            j != i && kept[j] && implies(strong, weak) && (j < i || !implies(weak, strong))
        });
    }
    let groups = groups.into_iter().zip(kept).filter(|&(_, keep)| keep);
    shared.extend(groups.flat_map(|((_, atoms), _)| atoms));
    shared
}

/// `row` with fewer locals: the atoms on locals use the values that the other atoms fix, a
/// local gets its residue test as a stride, and a local whose projection is exact and adds no
/// atom goes. `None` when the row is empty.
fn project_locals(row: Clause) -> Option<Clause> {
    let (mut bound, free): (Clause, Clause) = row.into_iter().partition(Atom::quantified);
    let values = pinned(&free, free.iter().flat_map(|a| a.0.variables()).collect());
    for Atom(f, _) in &mut bound {
        *f = f.replace(&known(&values));
    }
    bound.extend(free);
    let mut row = substitute_pinned(simplify(bound)?)?;
    for x in locals(&row) {
        let strided = super::envelope::rescale(&row, x)?.0.into_owned();
        row = match super::envelope::eliminate(&strided, x, true) {
            Ok(Some(next)) if next.len() <= strided.len() => simplify(next)?,
            // The local stays: its projection is not exact, or it is too large.
            _ => strided,
        };
    }
    Some(row)
}

/// `row` without the locals that `project_locals` removes, with one witness for each repeated
/// or implied group of locals, and with its locals numbered in the order of their atoms, where
/// the other locals count as one unknown. Clauses that differ only in the names of their locals
/// are then usually equal. Two locals with equal atoms keep the order of their old names.
/// `None` when the row is empty.
pub(super) fn canonical(row: Clause) -> Option<Clause> {
    if !quantified(&row) {
        return Some(row);
    }
    let row = share_witnesses(project_locals(row)?);
    let signature = |x: Var| {
        let mark = |v: Var| match v {
            v if v == x => Var::Temporary(0),
            v if v.is_local() => Var::Temporary(1),
            v => v,
        };
        let on_x = row.iter().filter(|a| a.0.contains(x));
        let mut atoms: Clause = on_x.map(|Atom(f, t)| Atom(f.rename(mark), t.clone())).collect();
        atoms.sort_unstable();
        atoms
    };
    let mut order: Vec<(Clause, Var)> =
        locals(&row).into_iter().map(|x| (signature(x), x)).collect();
    order.sort_unstable();
    let slots: BTreeMap<Var, Var> =
        order.into_iter().zip(0..).map(|((_, x), i)| (x, Var::Local(i))).collect();
    let mut row = rename(&row, |x| slots.get(&x).copied().unwrap_or(x));
    row.sort_unstable();
    Some(row)
}

/// `row` with each local that equals an affine form of the other variables, by an equality or by
/// two opposite bounds with a unit coefficient, replaced by that form. `None` when the row is
/// empty.
fn substitute_pinned(mut row: Clause) -> Option<Clause> {
    for x in locals(&row) {
        if let Some((value, d)) = definition(&row, x, &BTreeSet::new())
            && d.is_one()
        {
            row = substitute(&row, x, &value)?;
        }
    }
    Some(row)
}

impl Formula {
    /// The same points without the locals that equal an affine form of the other variables.
    pub(super) fn substitute_pinned(self) -> Self {
        Self(self.0.into_iter().filter_map(substitute_pinned).collect())
    }

    /// The same points. Each local of each clause is the floor of an affine form of the variables
    /// before it. A local that only asserts a point gets the domain where it exists.
    pub(super) fn defined(&self) -> Result<Self> {
        let mut out = Self::default();
        for row in &self.0 {
            let Some(row) = canonical(row.clone()) else { continue };
            let (shared, groups) = local_groups(row);
            let mut piece = Self::all(shared.iter().cloned());
            let mut searched = false;
            for (names, atoms) in groups {
                let known = triangular(&atoms, names.clone()).is_some();
                searched |= !known;
                let group = if known { Self(vec![atoms]) } else { domain(atoms, &names, &shared)? };
                piece = piece.and(&group)?;
            }
            out.append(if searched { piece.occupied()? } else { piece });
        }
        Ok(out)
    }

    /// Without the clauses that have no point.
    fn occupied(self) -> Result<Self> {
        let mut kept = Self::default();
        for row in self.0 {
            let piece = Self(vec![row]);
            if piece.feasible()? {
                kept.append(piece);
            }
        }
        Ok(kept)
    }

    /// The only way from a clause to a [`Piece`], over `inputs` input coordinates. Without axes
    /// the pieces test membership. With axes each clause must determine them.
    pub(crate) fn explicit_pieces(&self, axes: &[Var], inputs: usize) -> Result<Vec<Piece>> {
        let undetermined = Error::Unsupported("implicit quasi-affine function");
        if self.variables().any(|x| matches!(x, Var::Output(_)) && !axes.contains(&x)) {
            return Err(undetermined);
        }
        let steps = |row: &Clause| {
            let unknown = locals(row).into_iter().chain(axes.iter().copied());
            unique_steps(row, unknown.collect())
        };
        let mut out = Vec::with_capacity(self.0.len());
        for row in &self.0 {
            let Some(tidy) = canonical(row.clone()) else { continue };
            // The tidy clause can state a residue of an axis without the local that fixes it.
            let known = [&tidy, row].into_iter().find_map(|row| Some((row, steps(row)?)));
            if let Some((row, steps)) = known {
                out.extend(piece(row, steps, axes, inputs)?);
                continue;
            }
            let domain = Self(vec![tidy]);
            if !domain.feasible()? {
                continue;
            }
            if !domain.has_locals() {
                return Err(undetermined);
            }
            for row in domain.defined()?.0 {
                let Some(steps) = steps(&row) else { return Err(undetermined) };
                out.extend(piece(&row, steps, axes, inputs)?);
            }
        }
        Ok(out)
    }

    /// The same points with each clause in its `canonical` form, once, in the order of the first
    /// copies.
    pub(crate) fn canonical(self) -> Self {
        let mut rows: Vec<Clause> = self.0.into_iter().filter_map(canonical).collect();
        if rows.len() > 1 {
            let fresh: Vec<bool> = {
                let mut seen = BTreeSet::new();
                rows.iter().map(|row| seen.insert(row)).collect()
            };
            let mut fresh = fresh.into_iter();
            rows.retain(|_| fresh.next() == Some(true));
        }
        Self(rows)
    }
}

/// The values of the other variables for which some `names` meet `row`. Each clause is a region
/// of the search with its floors as locals, and can have no point. The context only shortens the
/// search.
fn domain(row: Clause, names: &BTreeSet<Var>, context: &[Atom]) -> Result<Formula> {
    let decisions: Vec<Var> = names.iter().copied().collect();
    let mut out = Formula::default();
    for side in split_exclusions(row, Var::is_local)? {
        // Each lower bound of a minimized variable can end a region.
        let bounds = |x: Var, lower: bool| {
            let slopes = side.iter().filter(|a| a.1 == Test::Nonnegative);
            let slopes = slopes.filter_map(|a| a.0.coefficient(x));
            slopes.filter(|c| c.is_positive() == lower).count()
        };
        let turned: BTreeSet<Var> =
            names.iter().copied().filter(|&x| bounds(x, false) < bounds(x, true)).collect();
        let side = mirror(&side, |x| turned.contains(&x));
        for (guard, _) in regions(&side, context, &decisions, 0, false)? {
            let Some(tidy) = canonical(guard.clone()) else { continue };
            let defined = triangular(&tidy, locals(&tidy)).is_some();
            out.0.push(if defined { tidy } else { guard });
        }
    }
    Ok(out)
}

/// The unknowns in an order where each has a floor of known variables and of those before it.
fn unique_steps(row: &Clause, mut unknown: BTreeSet<Var>) -> Option<Vec<Definition>> {
    if let Some(steps) = definitions(row, unknown.clone()) {
        return Some(steps);
    }
    let mut steps = vec![];
    while !unknown.is_empty() {
        let (x, found) = unknown.iter().find_map(|&x| {
            let step = |(n, d)| vec![(x, n, d)];
            let found = definition(row, x, &unknown).map(step);
            let found = found.or_else(|| residue_window(row, x, &unknown));
            Some((x, found.or_else(|| nested(row, x, &unknown).map(step))?))
        })?;
        unknown.remove(&x);
        steps.extend(found);
    }
    Some(steps)
}

/// The floor that `x` equals by the bounds that remain without the other unknowns. In
/// `v = floor(i / 4) mod 3` the outer quotient is `floor(i / 12)`.
fn nested(row: &Clause, x: Var, unknown: &BTreeSet<Var>) -> Option<FloorKey> {
    let mut row = row.clone();
    for &y in unknown.iter().filter(|&&y| y != x) {
        row = simplify(super::envelope::eliminate(&row, y, false).ok()??)?;
    }
    definition(&row, x, &BTreeSet::new())
}

/// `x` as the only member of its residue class in a window, without a variable of `unknown`.
/// From `m | k*x + b` with `g = gcd(k, m)` and `l <= c*x <= h` with `h - l < c*m/g` follows
/// `x = (r + m*q)/g` for `r = -inverse(k/g, m/g)*b` and `q = floor((g*h - c*r) / (c*m))`. The first
/// step gives `q` the name `x`. Another unknown with the coefficient `a` goes from the class with
/// the modulus `gcd(m, a)`.
fn residue_window(row: &[Atom], x: Var, unknown: &BTreeSet<Var>) -> Option<Vec<Definition>> {
    let known = |f: &Affine| f.variables().all(|v| !unknown.contains(&v));
    row.iter().find_map(|Atom(class, test)| {
        let Test::Divisible(m, true) = test else { return None };
        let (k, mut rest) = class.split_term(x)?;
        let mut m = m.clone();
        for &y in unknown {
            if let Some((a, others)) = rest.split_term(y) {
                (m, rest) = (m.gcd(&a), others);
            }
        }
        let inverse = k.extended_gcd(&m);
        let g = inverse.gcd;
        let mut residue = rest * -inverse.x;
        residue.reduce_mod(&m, true);
        row.iter().find_map(|Atom(upper, test)| {
            let (scale, end) =
                upper.split_term(x).filter(|(scale, end)| scale.is_negative() && known(end))?;
            let scale = -scale;
            let period = &scale * &m;
            let window = row.iter().any(|Atom(lower, test)| {
                *test == Test::Nonnegative
                    && lower.bound_width(upper).is_some_and(|width| width * &g < period)
            });
            (*test == Test::Nonnegative && window).then(|| {
                let member = residue.clone() + Affine::variable(x) * m.clone();
                vec![(x, end * g.clone() - residue.clone() * scale, period), (x, member, g.clone())]
            })
        })
    })
}

/// `row` with the value of each unknown written out. In a form of the result `Var::Output(k)` is
/// floor `k`. `None`: the clause is empty.
fn piece(
    row: &Clause,
    steps: Vec<Definition>,
    axes: &[Var],
    inputs: usize,
) -> Result<Option<Piece>> {
    let mut values = BTreeMap::new();
    let mut floors: Vec<Floor> = vec![];
    for (x, numerator, divisor) in steps {
        let (mut value, floor) = reduced_floor(&(numerator.replace(&known(&values)), divisor));
        if let Some((sign, (numerator, divisor))) = floor {
            let floor = Floor { numerator, divisor };
            let k = floors.iter().position(|old| *old == floor).unwrap_or(floors.len());
            if k == floors.len() {
                floors.push(floor);
            }
            let slot = u16::try_from(k);
            let slot = slot.map_err(|_| Error::cap(Cap::PresburgerExpansion))?;
            value = value + Affine::variable(Var::Output(slot)) * sign;
        }
        values.insert(x, value);
    }
    let value = known(&values);
    let tests = row.iter().map(|Atom(f, test)| Atom(f.replace(&value), test.clone())).collect();
    let bounds = floors.iter().zip(0..).flat_map(|(floor, k)| floor.bounds(Var::Output(k)));
    let (Some(tests), Some(bounds)) = (simplify(tests), simplify(bounds.collect())) else {
        return Ok(None);
    };
    // The bounds of a floor hold everywhere.
    let guards = tests.into_iter().filter(|a| !implies(&bounds, std::slice::from_ref(a)));
    Ok(Some(Piece {
        floors,
        guards: guards.map(|Atom(form, test)| Condition { form, test }).collect(),
        values: axes.iter().map(|&x| value(x)).collect(),
        input_arity: inputs,
    }))
}

/// The floors that `x` can equal, without a variable of `unknown`: those that fix `x`. Without
/// them, the greatest `x` under a sole upper bound and the least `x` over a sole lower bound,
/// when each atom on `x` is a bound: if some `x` meets the row, then each of these meets it.
fn floor_values(row: &[Atom], x: Var, unknown: &BTreeSet<Var>) -> Vec<FloorKey> {
    let fixed: Vec<_> = fixed_values(row, Some(x), unknown).map(floor).collect();
    if !fixed.is_empty() || row.iter().any(|a| a.1 != Test::Nonnegative && a.0.contains(x)) {
        return fixed;
    }
    let bounds = row.iter().filter_map(|a| a.0.split_term(x));
    let (upper, lower): (Vec<_>, Vec<_>) = bounds.partition(|(a, _)| a.is_negative());
    let sole = [upper, lower].into_iter().filter(|side| side.len() == 1).flatten();
    let floors = sole.map(|(a, rest)| {
        // A lower bound gives x >= ceil(-rest / a).
        if a.is_negative() { (rest, -a) } else { (Affine::constant(&a - 1) - rest, a) }
    });
    floors.filter(|(n, _)| n.variables().all(|v| !unknown.contains(&v))).collect()
}

impl Piece {
    /// `floor` as an affine form that reads the floors of the piece, if one of them gives it.
    pub(crate) fn stated(&self, floor: &Floor) -> Option<Affine> {
        let key = (floor.numerator.clone(), floor.divisor.clone());
        let (whole, rest) = reduced_floor(&key);
        let Some((sign, (numerator, divisor))) = rest else { return Some(whole) };
        let k = self.floors.iter().position(|old| {
            *old == Floor { numerator: numerator.clone(), divisor: divisor.clone() }
        })?;
        Some(whole + Affine::variable(Var::Output(u16::try_from(k).ok()?)) * sign)
    }
}

/// `floor(numerator / divisor)` as `whole + sign * floor(n / d)`. The coefficients of `n` are
/// centred residues without a common factor with `d`, the first one is positive, and the
/// constant is in `0..d`. Floors that differ by an affine form or by the direction of rounding
/// get the same `(n, d)`. An affine value has no floor.
pub(super) fn reduced_floor((numerator, divisor): &FloorKey) -> (Affine, Option<(Int, FloorKey)>) {
    let (constant, linear) = numerator.clone().into_linear();
    let mut n = linear.clone();
    n.reduce_mod(divisor, true);
    let mut whole = linear - n.clone();
    whole.divide_floor(divisor);
    let factor = n.iter().fold(divisor.clone(), |g, (_, a)| g.gcd(a));
    n.divide_floor(&factor);
    let d = divisor / &factor;
    let mut constant = constant.div_floor(&factor);
    let Some((_, first)) = n.terms().first() else {
        whole.shift(constant);
        return (whole, None);
    };
    let mut sign = Int::one();
    if first.is_negative() {
        // floor(c / d) = -floor((d - 1 - c) / d)
        n = -n;
        constant = &d - 1 - constant;
        sign = -sign;
    }
    whole.shift(constant.div_floor(&d) * &sign);
    n.shift(constant.mod_floor(&d));
    (whole, Some((sign, (n, d))))
}

/// Another name for each local, so that the names of locals are free for shared floors. No
/// temporary may have an index from `base` on.
pub(super) fn open(base: u32) -> impl Fn(Var) -> Var {
    move |x| if let Var::Local(i) = x { Var::Temporary(base + i) } else { x }
}

// A local is shareable only through its full definition, including any
// earlier floors in its numerator. A local alone has clause scope.
#[derive(Default)]
pub(super) struct Floors(BTreeMap<FloorKey, Var>);

impl Floors {
    fn name(&mut self, key: FloorKey) -> Var {
        let id = Var::Local(u32::try_from(self.0.len()).expect("few shared floors"));
        *self.0.entry(key).or_insert(id)
    }

    /// Each shared floor with the two bounds that define it.
    pub(super) fn bounds(&self) -> impl Iterator<Item = (Var, [Atom; 2])> + '_ {
        self.0.iter().map(|((numerator, divisor), &x)| {
            let floor = Floor { numerator: numerator.clone(), divisor: divisor.clone() };
            (x, floor.bounds(x))
        })
    }

    /// The same points as `row`, with each local as an affine form of shared floors: no clause
    /// for an empty row. `None` for a local that `floor_values` cannot give.
    pub(super) fn restate(&mut self, row: &Clause) -> Option<Formula> {
        let base = next_index(row.iter().flat_map(|a| a.0.variables()), temporary_index);
        let mut row = rename(row, open(base));
        loop {
            let pending: BTreeSet<Var> = row
                .iter()
                .flat_map(|a| a.0.variables())
                .filter(|&x| temporary_index(x).is_some_and(|i| i >= base))
                .collect();
            if pending.is_empty() {
                return Some(Formula(vec![row]));
            }
            // Prefer an affine value, then a floor that has a name, then a short numerator.
            let rank = |(_, floor): &(Affine, Option<(Int, FloorKey)>)| {
                floor
                    .as_ref()
                    .map(|(_, key)| (!self.0.contains_key(key), key.0.terms().len(), key.clone()))
            };
            let (x, (mut value, floor)) = pending.iter().find_map(|&x| {
                let values = floor_values(&row, x, &pending);
                Some((x, values.iter().map(reduced_floor).min_by_key(rank)?))
            })?;
            if let Some((sign, (numerator, divisor))) = floor {
                let y = self.name((numerator.clone(), divisor.clone()));
                row.extend(Floor { numerator, divisor }.bounds(y));
                value = value + Affine::variable(y) * sign;
            }
            let Some(replaced) = substitute(&row, x, &value) else {
                return Some(Formula::default());
            };
            row = replaced;
        }
    }

    /// Each clause as `restate` gives it. `None` past `limit` floors, because each one is an extra
    /// column in every clause that shares them.
    fn share(&mut self, formula: &Formula, limit: usize) -> Result<Option<Formula>> {
        let mut out = Formula::default();
        for row in &formula.0 {
            crate::runtime::charge(crate::Work::Region, 1)?;
            let restated = self
                .restate(row)
                .ok_or(Error::Unsupported("a local without a floor definition"))?;
            if self.0.len() > limit {
                return Ok(None);
            }
            out.append(restated);
        }
        out.absorb();
        Ok(Some(out))
    }
}

impl Formula {
    /// Each clause assigns the same unique values to these extra coordinates at a
    /// visible point. Their union can therefore be counted before projecting.
    pub(super) fn common_floors(
        &self,
        base: u32,
        axes: &[Var],
    ) -> Result<Option<(Self, Vec<Var>)>> {
        let [first, _, ..] = self.clauses() else { return Ok(None) };
        let steps_of = |row: &Clause| -> Result<_> {
            let terms: usize = row.iter().map(|a| a.0.terms().len()).sum();
            let names = locals(row);
            // Each missing coordinate can require an opposite-bound scan.
            let scans = row.len().saturating_mul(names.len());
            crate::runtime::charge(
                crate::Work::Region,
                1 + scans.saturating_mul(terms).div_ceil(32),
            )?;
            Ok(triangular(row, names))
        };
        let Some(steps) = steps_of(first)? else { return Ok(None) };
        let mut identical = true;
        for row in &self.0[1..] {
            let Some(next) = steps_of(row)? else { return Ok(None) };
            if next != steps {
                identical = false;
                break;
            }
        }
        let mut normalized = Self::default();
        let inputs: BTreeSet<_>;
        let (domain, names) = if identical {
            inputs = steps.iter().flat_map(|(_, num, _)| num.variables()).collect();
            let names = steps.into_iter().map(|(x, _, _)| x).collect::<BTreeSet<_>>();
            (self, names)
        } else {
            let mut storage = crate::runtime::Workspace::for_model(0)?;
            let mut floors = Floors::default();
            let mut shared = None;
            for row in &self.0 {
                let names = locals(row);
                let vars = row.iter().flat_map(|a| a.0.variables()).collect::<BTreeSet<_>>();
                // Substitution can make every guard dense and adds at most two bounds
                // for each original local. Limit speculative expansion per clause.
                let rows = row.len().saturating_add(2 * names.len());
                let cells = rows.saturating_mul(vars.len() + 1);
                if cells.saturating_mul(names.len().max(1)) > MAX_PIECES {
                    return Ok(None);
                }
                crate::runtime::charge(crate::Work::Region, names.len())?;
                crate::runtime::expansion(cells * names.len())?;
                storage.include::<Int>(cells)?;
                let Some(part) = floors.restate(row) else { return Ok(None) };
                let Some(row) = part.0.first() else { continue };
                let used = locals(row);
                if shared.as_ref().is_some_and(|previous| previous != &used) {
                    return Ok(None);
                }
                shared = Some(used);
                normalized.append(part);
            }
            inputs = floors.0.keys().flat_map(|(num, _)| num.variables()).collect();
            (&normalized, shared.unwrap_or_default())
        };
        let expose = open(base);
        // Slicing sums the last axis first. Sum the coordinates bounded by a
        // floor before projecting its quotient, keeping the numerator until last.
        let ordered = axes
            .iter()
            .copied()
            .filter(|x| inputs.contains(x))
            .chain(names.into_iter().map(&expose))
            .chain(axes.iter().copied().filter(|x| !inputs.contains(x)))
            .collect();
        Ok(Some((domain.rename(&expose), ordered)))
    }

    // A floor is total. Follow only the definitions each disjunct uses,
    // including the numerators of nested floors, then simplify once.
    pub(crate) fn with_floor_bounds(self, floors: &BTreeMap<Var, [Atom; 2]>) -> Self {
        if floors.is_empty() {
            return self;
        }
        let mut out = Self::default();
        for mut row in self.0 {
            let mut needed = BTreeMap::new();
            let mut pending = vec![row.as_slice()];
            while let Some(group) = pending.pop() {
                for x in group.iter().flat_map(|a| a.0.variables()) {
                    if let Some((id, bounds)) = floors.get_key_value(&x)
                        && needed.insert(id, bounds).is_none()
                    {
                        pending.push(bounds);
                    }
                }
            }
            if needed.is_empty() {
                out.0.push(row);
            } else {
                row.extend(needed.into_values().flatten().cloned());
                out.push_clause(row);
            }
        }
        out
    }

    /// `self` with the floors of `other` as further locals, and what each clause of `other` tests
    /// under them. A floor has one value everywhere, so these tests can be negated, also next to
    /// the locals of `self`, which only assert that a point exists. `None` past `limit` floors.
    pub(super) fn share_floors(
        &self,
        other: &Self,
        limit: usize,
    ) -> Result<Option<(Self, Vec<Clause>)>> {
        let mut floors = Floors::default();
        let Some(mut tests) = floors.share(other, limit)? else { return Ok(None) };
        let bounds: Clause = floors.bounds().flat_map(|(_, bounds)| bounds).collect();
        let offset = u32::try_from(floors.0.len()).expect("few shared floors");
        let apart = |x: Var| if let Var::Local(i) = x { Var::Local(i + offset) } else { x };
        let mut left = Self::default();
        for row in &self.0 {
            let mut row = rename(row, apart);
            row.extend_from_slice(&bounds);
            left.push_clause(row);
        }
        for row in &mut tests.0 {
            row.retain(|a| !bounds.contains(a));
        }
        Ok(Some((left, tests.0)))
    }

    // With the other variables fixed, this conjunction is a single interval
    // on a lattice. Its endpoint is the point whose neighbor fails a bound.
    // Without a bound on this side there is no endpoint to state.
    pub(super) fn interval_endpoint(&self, var: Var, first: bool) -> Result<Option<Self>> {
        let [row] = self.0.as_slice() else { return Ok(None) };
        let independent: Vec<_> = row.iter().filter(|a| !a.0.contains(var)).cloned().collect();
        if definitions(&independent, locals(row)).is_none() {
            return Ok(None);
        }
        let mut step = Int::one();
        let mut bounds = vec![];
        for Atom(expr, test) in row {
            let Some(c) = expr.coefficient(var) else { continue };
            match test {
                Test::Equal => return Ok(Some(self.clone())),
                Test::Divisible(d, true) => step = step.lcm(&(d / c.gcd(d))),
                Test::Nonnegative if first == c.is_positive() => bounds.push((expr, c.abs())),
                Test::Nonnegative => (),
                _ => return Ok(None),
            }
        }
        if bounds.is_empty() {
            return Ok(None);
        }
        check_size(row.len(), bounds.len())?;
        let mut selected = Self::default();
        for (expr, c) in bounds {
            let tight = Atom::ge(Affine::constant(&step * c - 1) - expr.clone());
            selected.push_clause(row.iter().cloned().chain([tight]).collect());
        }
        Ok(Some(selected))
    }
}

impl Piece {
    /// The points of the piece over the input coordinates, with each floor as a local.
    pub(crate) fn domain(&self) -> Formula {
        let guards = self.guards.iter().map(|guard| Atom(guard.form.clone(), guard.test.clone()));
        let floors = self.floors.iter().zip(0..);
        let floors = floors.flat_map(|(floor, k)| floor.bounds(Var::Output(k)));
        let points = Formula::all(guards.chain(floors));
        points.rename(|x| if let Var::Output(k) = x { Var::Local(k.into()) } else { x }).canonical()
    }
}
