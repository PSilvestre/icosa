//! Plan storage and rank schedules of [`icosa`] problems.
//!
//! - [`memory`] assigns reusable slots to a finite plan.
//! - [`retention`] measures live storage under a supplied clock and layout.
//! - [`timeline`] runs a finite plan on resources with capacities.
//! - [`objectives`] ranks schedules over a bounded parameter context.
//!
//! Every call runs under the active [`icosa::Request`].
pub mod memory;
pub mod objectives;
mod replay;
pub mod retention;
mod text;
pub mod timeline;

#[cfg(doctest)]
mod guides {
    #[doc = include_str!("../../docs/memory.md")]
    mod memory {}
    #[doc = include_str!("../../docs/objectives.md")]
    mod objectives {}
    #[doc = include_str!("../../docs/retention.md")]
    mod retention {}
}

use icosa::{Builder, Error, Expr, Name, Result, Set, Tuple, Work, runtime};

fn invalid(message: impl Into<String>) -> Error {
    Error::Invalid(message.into())
}

/// The visits that cost one unit of work.
const BLOCK: usize = 32;

/// Charge a loop before it runs. A short one only checks that the request goes on.
fn traverse(visits: usize) -> Result<()> {
    runtime::charge(Work::Traversal, visits / BLOCK)
}

/// The parameter values of `context` as a set of `[]`.
fn region(context: &Set) -> Result<Set> {
    Builder::default().set(Tuple::scalar(Name::ANONYMOUS), [])?.assuming(context)
}

/// Names for the coordinates of a tuple that a builder binds.
fn variables(count: usize) -> Vec<Expr> {
    (0..count).map(|i| Expr::var(Name::text(&format!("t{i}")))).collect()
}
