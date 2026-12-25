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

use icosa::{Builder, Error, Expr, Name, Result, Set, algebra::Tuple, runtime::Traversal};

fn invalid(message: impl Into<String>) -> Error {
    Error::Invalid(message.into())
}

/// Charge one loop before it runs.
fn traverse(visits: usize) -> Result<()> {
    Traversal::default().add(visits)
}

/// The parameter values of `context` as a set of `[]`.
fn region(context: &Set) -> Result<Set> {
    Builder::default().set(Tuple::scalar(Name::ANONYMOUS), [])?.assuming(context)
}

/// Names for the coordinates of a tuple that a builder binds.
fn variables(count: usize) -> Vec<Expr> {
    (0..count).map(|i| Expr::var(Name::text(&format!("t{i}")))).collect()
}
