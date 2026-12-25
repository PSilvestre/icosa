//! Unions of integer tuple spaces and the operations that keep each space distinct.
mod coordinates;
mod endpoints;
mod functions;
mod points;
mod union;
pub(super) mod view;
pub(in crate::algebra) use coordinates::{
    OUTPUT, append_outputs, axis_values, parameter_values, pivot, replaced,
};
pub(crate) use coordinates::{
    Side, bind, bind_known, coordinates, lex_less, lex_positive, rename, swap, witness,
};
pub(in crate::algebra) use endpoints::endpoint;
pub use functions::Piecewise;
pub(in crate::algebra) use functions::unique_in_space;
pub(in crate::algebra) use points::{scan, scan_allowance};
pub(crate) use union::{COALESCE_PAIRS, Pair, aligned};
pub(in crate::algebra) use union::{
    Pieces, include_params, lookup, ordered_params, outputs_from, parameter,
};
pub use union::{Relation, Set, Union};
