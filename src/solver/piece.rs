//! Conjunctions with each floor and each value written as an executable affine form.
use super::{Affine, Atom, Test};
use crate::name::Var;
use crate::runtime::Traversal;
use crate::{Error, Int, Name, Result, Values, invalid};
use num_integer::Integer;

/// A variable of an executable form.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Index {
    /// Input coordinate `k` of the piece or statement.
    Coordinate(u16),
    /// Floor `k` of the enclosing piece or scope, in definition order.
    Floor(u16),
    Parameter(Name),
    /// Coordinate `k` of an enclosing scope, counted from the outermost one. The pieces of a
    /// set or a relation have none.
    Outer(u32),
}

impl Index {
    /// The terms of an executable form, in variable order.
    pub fn terms(form: &Affine) -> impl ExactSizeIterator<Item = (Index, &Int)> {
        form.iter().map(|(x, a)| (Self::of(x), a))
    }

    /// The form that reads only this variable.
    pub fn affine(self) -> Affine {
        Affine::variable(self.var())
    }

    pub(crate) fn of(var: Var) -> Self {
        match var {
            Var::Input(k) => Self::Coordinate(k),
            Var::Output(k) => Self::Floor(k),
            Var::Parameter(name) => Self::Parameter(name),
            Var::Temporary(k) => Self::Outer(k),
            Var::Local(_) => unreachable!("an executable form reads {var}"),
        }
    }

    pub(crate) fn var(self) -> Var {
        match self {
            Self::Coordinate(k) => Var::Input(k),
            Self::Floor(k) => Var::Output(k),
            Self::Parameter(name) => Var::Parameter(name),
            Self::Outer(k) => Var::Temporary(k),
        }
    }
}

/// The value `floor(numerator / divisor)`. The divisor is positive. The numerator reads
/// coordinates, parameters and earlier floors.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Floor {
    pub numerator: Affine,
    pub divisor: Int,
}

impl Floor {
    /// The bounds `0 <= numerator - divisor*x < divisor`, which make `x` the floor.
    pub(crate) fn bounds(&self, x: Var) -> [Atom; 2] {
        let multiple = Affine::variable(x) * self.divisor.clone();
        Atom::remainder_bounds(self.numerator.clone() - multiple, self.divisor.clone())
    }

    /// The floor as an affine form, if the divisor divides every coefficient.
    pub(crate) fn exact(&self) -> Option<Affine> {
        if !self.numerator.iter().all(|(_, c)| c.is_multiple_of(&self.divisor)) {
            return None;
        }
        let terms = self.numerator.iter().map(|(x, c)| (x, c / &self.divisor));
        let constant = self.numerator.intercept().div_floor(&self.divisor);
        Some(Affine::from_coefficients(constant, terms))
    }

    /// The bound without a common divisor. A lower bound rounds up.
    pub(crate) fn reduced(self, up: bool) -> Self {
        let common = self.numerator.iter().fold(self.divisor.clone(), |d, (_, c)| d.gcd(c));
        let terms = self.numerator.iter().map(|(x, c)| (x, c / &common));
        let n = self.numerator.intercept();
        let n = if up { n.div_ceil(&common) } else { n.div_floor(&common) };
        Self { numerator: Affine::from_coefficients(n, terms), divisor: self.divisor / common }
    }
}

/// A test of a form against zero.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Condition {
    pub form: Affine,
    pub test: Test,
}

/// One conjunction with every floor written out: conditions on the input coordinates and the
/// parameters, and the output coordinates there. Read a form with [`Index::terms`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Piece {
    pub(crate) floors: Vec<Floor>,
    pub(crate) guards: Vec<Condition>,
    pub(crate) values: Vec<Affine>,
    pub(crate) input_arity: usize,
}

impl Piece {
    /// The floors in definition order. [`Index::Floor`] is a position in this list.
    pub fn floors(&self) -> &[Floor] {
        &self.floors
    }

    /// `floor` as an affine form that reads the floors of the piece, if one of them gives it.
    pub(crate) fn stated(&self, floor: &Floor) -> Option<Affine> {
        let key = (floor.numerator.clone(), floor.divisor.clone());
        let (whole, rest) = super::definitions::reduced_floor(&key);
        let Some((sign, (numerator, divisor))) = rest else { return Some(whole) };
        let k = self.floors.iter().position(|old| {
            *old == Floor { numerator: numerator.clone(), divisor: divisor.clone() }
        })?;
        Some(whole + Affine::variable(Var::Output(u16::try_from(k).ok()?)) * sign)
    }

    /// The conditions, which all hold on the piece.
    pub fn guards(&self) -> &[Condition] {
        &self.guards
    }

    /// The output coordinates in order. A piece of a set has none.
    pub fn values(&self) -> &[Affine] {
        &self.values
    }

    /// The output coordinates at `input`, or `None` outside the piece. Every parameter that
    /// the piece reads needs a value.
    pub fn evaluate(&self, input: &[Int], params: &Values) -> Result<Option<Vec<Int>>> {
        if input.len() != self.input_arity {
            return Err(invalid("expected one value per input coordinate"));
        }
        self.check_parameters(params)?;
        let at = |form: &Affine, floors: &[Int]| {
            form.evaluate_by(|x| match x {
                Var::Input(k) => input.get(usize::from(k)),
                Var::Output(k) => floors.get(usize::from(k)),
                Var::Parameter(name) => params.get(&name),
                Var::Local(_) | Var::Temporary(_) => None,
            })
        };
        let mut floors = Vec::with_capacity(self.floors.len());
        for Floor { numerator, divisor } in &self.floors {
            let value = at(numerator, &floors)?.div_floor(divisor);
            floors.push(value);
        }
        for Condition { form, test } in &self.guards {
            if !test.holds(&at(form, &floors)?) {
                return Ok(None);
            }
        }
        self.values.iter().map(|form| at(form, &floors)).collect::<Result<_>>().map(Some)
    }

    /// Require a value for each parameter. The first missing name in name order is the error.
    fn check_parameters(&self, params: &Values) -> Result<()> {
        let floors = self.floors.iter().map(|floor| &floor.numerator);
        let guards = self.guards.iter().map(|guard| &guard.form);
        let mut visits = Traversal::default();
        let mut missing: Option<Name> = None;
        for form in floors.chain(guards).chain(&self.values) {
            visits.add(form.terms().len() + 1)?;
            let unbound = form.parameters().map(|(name, _)| name);
            missing = missing.into_iter().chain(unbound.filter(|n| !params.contains_key(n))).min();
        }
        missing.map_or(Ok(()), |name| Err(Error::Missing(name.to_string())))
    }
}
