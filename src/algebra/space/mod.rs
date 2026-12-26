//! Unions of integer tuple spaces and the operations that keep each space distinct.
mod axes;
mod coordinates;
mod endpoints;
mod evaluate;
mod functions;
mod image;
mod points;
mod pointwise;
mod union;
pub(super) mod view;
pub(in crate::algebra) use axes::{
    OUTPUT, append_outputs, axis_values, parameter, parameter_values, pivot, replaced,
};
pub(crate) use axes::{
    Side, Sign, bind, bind_known, coordinates, lex_less, lex_not_after, rename, same_coordinates,
    swap, where_signs, witness,
};
pub use evaluate::PreparedPiecewise;
pub use functions::Piecewise;
pub(in crate::algebra) use functions::unique_in_space;
pub(crate) use image::EndpointPair;
pub(in crate::algebra) use points::{scan, scan_allowance};
pub(crate) use union::{COALESCE_PAIRS, Pair, aligned};
pub(in crate::algebra) use union::{
    Pieces, endpoint, include_params, lookup, ordered_params, outputs_from,
};
pub use union::{Relation, Set, Union};
