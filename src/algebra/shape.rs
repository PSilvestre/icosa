//! Tuple spaces: a named tuple, a named pair of spaces, or the parameter-only space.
use crate::name::tuple_word;
use crate::{Int, Name};
use std::fmt::{self, Display};

/// Invalid structure of a tuple space.
#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
#[non_exhaustive]
pub enum SpaceError {
    #[error("tuple arity overflow")]
    Arity,
    #[error("tuple nesting exceeds 128 levels")]
    Depth,
    #[error("a parameter space cannot be part of a pair")]
    ParameterInPair,
    #[error("expected flat tuple")]
    ExpectedTuple,
}

/// The space of one tuple. Coordinates run left to right through the leaves of a pair,
/// including anonymous and zero-dimensional leaves. A space has at most `u16::MAX`
/// coordinates and at most 128 levels of pairs.
///
/// [`Space::PARAMETERS`] holds the points of a parameter-only set such as `{ : n > 0 }`.
/// It is not a relation endpoint and not a part of a pair. An anonymous zero-dimensional
/// tuple `{ [] }` is a different space.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Space(Shape);

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum Shape {
    Parameters,
    Tuple(Name, u16),
    Pair(Name, Box<(Space, Space)>),
}

/// What the operations of a union read from its key. Only this crate can name this trait.
pub trait Sides: Clone + Ord + Send + Sync + 'static {
    /// The space of the input coordinates and, for a pair, that of the output coordinates.
    fn sides(&self) -> (&Space, Option<&Space>);

    /// The number of input and output coordinates.
    fn arities(&self) -> (usize, usize) {
        let (input, output) = self.sides();
        (input.arity(), output.map_or(0, Space::arity))
    }
}

impl Sides for Space {
    fn sides(&self) -> (&Space, Option<&Space>) {
        (self, None)
    }
}

impl Sides for (Space, Space) {
    fn sides(&self) -> (&Space, Option<&Space>) {
        (&self.0, Some(&self.1))
    }
}

/// The key of a [`Union`](super::Union): the [`Space`] of its points or the two spaces of its
/// pairs. No other type implements it.
pub trait Key: Sides {}

impl<K: Sides> Key for K {}

pub(crate) fn check_depth(depth: usize) -> Result<(), SpaceError> {
    if depth > 128 {
        return Err(SpaceError::Depth);
    }
    Ok(())
}

fn check_arity(n: usize) -> Result<u16, SpaceError> {
    u16::try_from(n).map_err(|_| SpaceError::Arity)
}

impl Space {
    pub const PARAMETERS: Self = Self(Shape::Parameters);
    /// The anonymous zero-dimensional tuple `[]`.
    pub(crate) const SCALAR: Self = Self(Shape::Tuple(Name::ANONYMOUS, 0));

    pub fn tuple(name: impl Into<Name>, arity: usize) -> Result<Self, SpaceError> {
        Ok(Self(Shape::Tuple(name.into(), check_arity(arity)?)))
    }

    /// The space `name[left -> right]`.
    pub fn pair(name: impl Into<Name>, left: Self, right: Self) -> Result<Self, SpaceError> {
        if left == Self::PARAMETERS || right == Self::PARAMETERS {
            return Err(SpaceError::ParameterInPair);
        }
        check_depth(left.depth().max(right.depth()) + 1)?;
        check_arity(left.arity() + right.arity())?;
        Ok(Self(Shape::Pair(name.into(), Box::new((left, right)))))
    }

    /// The name of the tuple. The parameter space is anonymous.
    pub fn name(&self) -> Name {
        match &self.0 {
            Shape::Parameters => Name::ANONYMOUS,
            Shape::Tuple(name, _) | Shape::Pair(name, _) => *name,
        }
    }

    pub fn arity(&self) -> usize {
        match &self.0 {
            Shape::Parameters => 0,
            Shape::Tuple(_, n) => usize::from(*n),
            Shape::Pair(_, parts) => parts.0.arity() + parts.1.arity(),
        }
    }

    /// The two spaces of a pair.
    pub fn parts(&self) -> Option<(&Self, &Self)> {
        match &self.0 {
            Shape::Pair(_, parts) => Some((&parts.0, &parts.1)),
            _ => None,
        }
    }

    fn depth(&self) -> usize {
        self.parts().map_or(0, |(a, b)| a.depth().max(b.depth()) + 1)
    }

    pub(super) fn renamed(&self, name: Name) -> Result<Self, SpaceError> {
        match self.0 {
            Shape::Tuple(_, n) => Ok(Self(Shape::Tuple(name, n))),
            _ => Err(SpaceError::ExpectedTuple),
        }
    }

    /// The same tuple with another arity.
    pub(crate) fn with_arity(&self, arity: usize) -> Result<Self, SpaceError> {
        match &self.0 {
            Shape::Tuple(name, _) => Self::tuple(*name, arity),
            _ => Err(SpaceError::ExpectedTuple),
        }
    }

    /// Write the tuple text with `coordinate` for each coordinate, in order.
    /// The parameter space writes nothing.
    pub(crate) fn write<W: fmt::Write>(
        &self,
        out: &mut W,
        coordinate: &mut impl FnMut(&mut W, usize) -> fmt::Result,
    ) -> fmt::Result {
        self.write_from(out, 0, coordinate)
    }

    fn write_from<W: fmt::Write>(
        &self,
        out: &mut W,
        start: usize,
        coordinate: &mut impl FnMut(&mut W, usize) -> fmt::Result,
    ) -> fmt::Result {
        let name = self.name();
        if name != Name::ANONYMOUS {
            out.write_str(&tuple_word(name))?;
        }
        match &self.0 {
            Shape::Parameters => return Ok(()),
            Shape::Tuple(_, n) => {
                out.write_char('[')?;
                for i in 0..usize::from(*n) {
                    if i > 0 {
                        out.write_char(',')?;
                    }
                    coordinate(out, start + i)?;
                }
            }
            Shape::Pair(_, parts) => {
                out.write_char('[')?;
                parts.0.write_from(out, start, coordinate)?;
                out.write_str(" -> ")?;
                parts.1.write_from(out, start + parts.0.arity(), coordinate)?;
            }
        }
        out.write_char(']')
    }
}

/// One integer point of a tuple space.
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct Point {
    pub space: Space,
    pub coordinates: Vec<Int>,
}

impl Point {
    /// A point of the flat tuple `name`. Panics past `u16::MAX` coordinates.
    pub fn new(
        name: impl Into<Name>,
        coordinates: impl IntoIterator<Item = impl Into<Int>>,
    ) -> Self {
        let coordinates: Vec<Int> = coordinates.into_iter().map(Into::into).collect();
        let space = Space::tuple(name, coordinates.len()).expect("too many point coordinates");
        Self { space, coordinates }
    }
}

impl Display for Point {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.space.write(f, &mut |f, i| match self.coordinates.get(i) {
            Some(x) => write!(f, "{x}"),
            None => Ok(()),
        })
    }
}

impl serde::Serialize for Point {
    fn serialize<S: serde::Serializer>(&self, out: S) -> std::result::Result<S::Ok, S::Error> {
        out.collect_str(self)
    }
}
