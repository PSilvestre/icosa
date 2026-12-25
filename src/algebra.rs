//! Integer sets and relations over named tuple spaces.
//!
//! Parse a [`Set`] of points and a [`Relation`] of pairs, or construct them
//! with [`Builder`]. Apply a relation with [`Relation::image`] and compose
//! relations in traversal order with [`Relation::then`].
//!
//! ```
//! use icosa::{Relation, Set, Values};
//! let reads: Relation = "[N] -> { C[i] -> A[i+1] : 0 <= i < N }".parse()?;
//! let active: Set = "{ C[0]; C[2] }".parse()?;
//! let inputs = reads.image(&active)?.bind(&Values::from([("N".into(), 2.into())]))?;
//! assert!(inputs.is_equal(&"{ A[1] }".parse()?)?);
//! # Ok::<(), icosa::Error>(())
//! ```
mod builder;
mod cardinality;
mod closure;
mod comparison;
mod extrema;
mod flow;
mod image;
pub(crate) use image::EndpointPair;
mod interchange;
mod piece;
mod quasipolynomial;
mod shape;
pub(crate) use shape::check_depth;
pub use shape::{Key, Space, SpaceError};
mod space;
use crate::name::Assignment;
pub use crate::solver::{Condition, Floor, Index, Piece};
use crate::{Int, Name};
pub(crate) use builder::Definitions;
pub use builder::{Builder, Expr, Predicate, Tuple, set, tuple};
pub use cardinality::{PiecewisePolynomial, Polynomial};
pub use closure::{Closure, Demand, DemandResult, DemandStatus, Scope};
pub(crate) use closure::{Walk, WalkSearch};
pub use comparison::PreparedComparison;
pub use extrema::{AxisBounds, FiberStride, ParametricVertex, Stride};
pub(crate) use flow::ConflictOrder;
pub use flow::{Flow, Wrapped};
pub use interchange::{
    BasicPiece, BasicView, Dim, LinearForm, MatrixLimits, SparseConstraintMatrices,
};
pub use quasipolynomial::{QuasiFold, QuasiPolynomial};
pub(crate) use space::view::{
    Identity, PairView, PieceMap, Sign, lex_not_after, same_coordinates, where_signs,
};
pub(crate) use space::{
    COALESCE_PAIRS, Pair, Side, aligned, bind, bind_known, coordinates, lex_less, lex_positive,
    rename, swap, witness,
};
use space::{
    Pieces, lookup, ordered_params, outputs_from, parameter_values, pivot, scan, scan_allowance,
};
pub use space::{Piecewise, Relation, Set, Union};
use std::fmt::{self, Display};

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

    fn from_values(space: &Space, side: Side, values: &Assignment) -> Self {
        let coordinates =
            side.vars(space.arity()).map(|x| values.get(&x).cloned().unwrap_or_default());
        Self { space: space.clone(), coordinates: coordinates.collect() }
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
