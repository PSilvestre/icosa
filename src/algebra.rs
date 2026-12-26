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
pub(crate) mod builder;
mod cardinality;
mod closure;
mod comparison;
mod extrema;
mod flow;
mod interchange;
mod piece;
mod quasipolynomial;
pub(crate) mod shape;
pub use crate::int::OutOfRange;
pub(crate) use shape::check_depth;
pub use shape::{Key, SpaceError};
pub(crate) use shape::{Point, Space};
pub(crate) mod space;
pub use crate::solver::{Condition, Floor, Index, Piece, Test};
pub(crate) use builder::Definitions;
pub use builder::{Predicate, Tuple, set, tuple};
pub use cardinality::{PiecewisePolynomial, Polynomial};
pub use closure::{Closure, Demand, DemandResult, DemandStatus, Scope};
pub(crate) use closure::{Walk, WalkSearch};
pub use comparison::PreparedComparison;
pub use extrema::{AxisBounds, FiberStride, Hull, ParametricVertex, Stride};
pub(crate) use flow::ConflictOrder;
pub use flow::{Flow, Wrapped};
pub use interchange::{
    BasicPiece, BasicView, Dim, LinearForm, MatrixLimits, SparseConstraintMatrices,
};
pub use quasipolynomial::{QuasiFold, QuasiPolynomial};
pub(crate) use space::view::{Identity, PairView, PieceMap};
pub(crate) use space::{
    COALESCE_PAIRS, EndpointPair, Pair, Side, Sign, aligned, bind, bind_known, coordinates,
    lex_less, lex_not_after, rename, same_coordinates, swap, where_signs, witness,
};
use space::{Pieces, lookup, ordered_params, outputs_from, parameter_values, scan, scan_allowance};
pub use space::{Piecewise, PreparedPiecewise, Union};
pub(crate) use space::{Relation, Set};
