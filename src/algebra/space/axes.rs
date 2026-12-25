//! Tuple coordinates and parameters as the variables of a formula: renaming, values and order.
use crate::algebra::{Point, Space};
use crate::name::{Assignment, Var};
use crate::solver::{Atom, Formula, Test};
use crate::{Affine, Error, Name, Result, Values};
use std::borrow::Cow;

/// The coordinates of one endpoint, or the temporary copies that an operation adds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Side {
    Input,
    Output,
    Temporary,
}

impl Side {
    /// Coordinate `i`. A tuple has at most `u16::MAX` coordinates.
    pub(crate) fn var(self, i: usize) -> Var {
        match self {
            Self::Input => Var::Input(narrow(i)),
            Self::Output => Var::Output(narrow(i)),
            Self::Temporary => Var::Temporary(u32::from(narrow(i))),
        }
    }

    pub(crate) fn vars(self, n: usize) -> impl Iterator<Item = Var> + Clone {
        (0..n).map(move |i| self.var(i))
    }

    pub(crate) fn index(self, x: Var) -> Option<usize> {
        match (self, x) {
            (Self::Input, Var::Input(i)) | (Self::Output, Var::Output(i)) => Some(usize::from(i)),
            (Self::Temporary, Var::Temporary(i)) => usize::try_from(i).ok(),
            _ => None,
        }
    }

    /// The other endpoint. A temporary stays a temporary.
    pub(in crate::algebra) fn opposite(self) -> Self {
        match self {
            Self::Input => Self::Output,
            Self::Output => Self::Input,
            Self::Temporary => Self::Temporary,
        }
    }
}

fn narrow(i: usize) -> u16 {
    u16::try_from(i).expect("a coordinate index fits a tuple arity")
}

pub(crate) fn coordinates(p: &Point, side: Side) -> impl Iterator<Item = Atom> {
    side.vars(p.coordinates.len())
        .zip(&p.coordinates)
        .map(|(x, value)| Atom::eq(Affine::variable(x) - Affine::constant(value.clone())))
}

/// Move the coordinates of side `from` to side `to`.
pub(crate) fn rename(f: &Formula, from: Side, to: Side) -> Formula {
    f.rename(|x| from.index(x).map_or(x, |i| to.var(i)))
}

/// Move the output coordinates after the first `n` coordinates of `side`.
pub(in crate::algebra) fn append_outputs(f: &Formula, side: Side, n: usize) -> Formula {
    f.rename(|x| Side::Output.index(x).map_or(x, |i| side.var(n + i)))
}

/// Swap the input and output coordinates.
pub(crate) fn swap(x: Var) -> Var {
    match x {
        Var::Input(i) => Var::Output(i),
        Var::Output(i) => Var::Input(i),
        _ => x,
    }
}

// An equality with just one unknown fixes that coordinate whenever the
// guard holds, even if the coefficient is not a unit.
pub(in crate::algebra) fn pivot(atom: &Atom, side: Side) -> Option<(usize, Var)> {
    if atom.1 != Test::Equal {
        return None;
    }
    let mut unknown = atom.0.variables().filter(|&x| side.index(x).is_some() || x.is_local());
    let x = unknown.next()?;
    if unknown.next().is_some() {
        return None;
    }
    Some((side.index(x)?, x))
}

pub(crate) fn bind<'a>(f: &'a Formula, params: &Values) -> Result<Cow<'a, Formula>> {
    let mut required = f.variables().filter_map(parameter).peekable();
    if required.peek().is_none() {
        return Ok(Cow::Borrowed(f));
    }
    if let Some(name) = required.filter(|x| !params.contains_key(x)).min() {
        return Err(Error::Missing(name.to_string()));
    }
    Ok(Cow::Owned(bind_known(f, params)))
}

pub(crate) fn bind_known(f: &Formula, params: &Values) -> Formula {
    if params.is_empty() {
        return f.clone();
    }
    f.replace(|x| match parameter(x).and_then(|name| params.get(&name)) {
        Some(value) => Affine::constant(value.clone()),
        None => Affine::variable(x),
    })
}

pub(in crate::algebra) fn parameter_values(values: &Assignment) -> Values {
    values.iter().filter_map(|(&x, v)| Some((parameter(x)?, v.clone()))).collect()
}

pub(crate) fn witness(left: &Space, right: &Space, values: &Assignment) -> (Point, Point, Values) {
    (
        Point::from_values(left, Side::Input, values),
        Point::from_values(right, Side::Output, values),
        parameter_values(values),
    )
}

/// Strict lexicographic order from the coordinates of `left` to those of `right`.
pub(crate) fn lex_less(left: Side, right: Side, n: usize) -> Formula {
    let mut result = Formula::default();
    let mut prefix = Vec::new();
    for (a, b) in left.vars(n).zip(right.vars(n)) {
        let diff = Affine::variable(b) - Affine::variable(a);
        let strict = Sign::Positive.test(diff.clone());
        result.push_clause(prefix.iter().cloned().chain([strict]).collect());
        prefix.push(Sign::Zero.test(diff));
    }
    result
}

/// The one output coordinate of a scalar function or of the values of an axis.
pub(in crate::algebra) const OUTPUT: Var = Var::Output(0);

/// The values that one of the `arity` coordinates of `side` takes, as [`OUTPUT`].
pub(in crate::algebra) fn axis_values(
    f: &Formula,
    side: Side,
    arity: usize,
    axis: usize,
) -> Result<Formula> {
    let x = side.var(axis);
    let values = f.clone().project(side.vars(arity).filter(|&v| v != x))?;
    Ok(replaced(&values, x, OUTPUT))
}

/// The formula with the variable `new` in place of `old`.
pub(in crate::algebra) fn replaced(f: &Formula, old: Var, new: Var) -> Formula {
    f.rename(|x| if x == old { new } else { x })
}

pub(in crate::algebra) fn parameter(x: Var) -> Option<Name> {
    if let Var::Parameter(name) = x { Some(name) } else { None }
}

/// A sign test on an integer affine form.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Sign {
    Negative,
    Zero,
    Positive,
    Nonzero,
}

impl Sign {
    pub(crate) fn predicate(self, form: Affine) -> Formula {
        Formula::all([self.test(form)])
    }

    pub(in crate::algebra) fn test(self, form: Affine) -> Atom {
        match self {
            Self::Negative => Atom::ge(-form - Affine::constant(1)),
            Self::Zero => Atom::eq(form),
            Self::Nonzero => Atom::ne(form),
            Self::Positive => Atom::ge(form - Affine::constant(1)),
        }
    }
}

/// The points of `points` where every form has its sign.
pub(crate) fn where_signs(
    points: &Formula,
    forms: impl IntoIterator<Item = (Affine, Sign)>,
) -> Result<Formula> {
    points.and(&Formula::all(forms.into_iter().map(|(form, sign)| sign.test(form))))
}

/// The pairs whose endpoints agree on each of their first `n` coordinates.
pub(crate) fn same_coordinates(n: usize) -> Formula {
    let equal = Side::Input
        .vars(n)
        .zip(Side::Output.vars(n))
        .map(|(a, b)| Atom::eq(Affine::variable(a) - Affine::variable(b)));
    Formula::all(equal)
}

/// The pairs whose second endpoint does not come after the first lexicographically.
pub(crate) fn lex_not_after(n: usize) -> Formula {
    let mut bad = lex_less(Side::Output, Side::Input, n);
    bad.union(&same_coordinates(n));
    bad
}

impl Point {
    pub(in crate::algebra) fn from_values(space: &Space, side: Side, values: &Assignment) -> Self {
        let coordinates =
            side.vars(space.arity()).map(|x| values.get(&x).cloned().unwrap_or_default());
        Self { space: space.clone(), coordinates: coordinates.collect() }
    }
}
