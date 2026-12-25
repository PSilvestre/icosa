//! Icosa works with integer points, relations between them and execution orders.
//!
//! ## Follow a read
//!
//! A [`Set`] contains points. A [`Relation`] contains pairs. Here each arrow
//! goes from a consumer to the buffer element it reads. Two consumers can
//! read the same element.
//!
//! ```
//! use icosa::{Relation, Set};
//!
//! let reads: Relation = "{ C[i] -> P[i % 3] : 0 <= i < 8 }".parse()?;
//! let active: Set = "{ C[0]; C[1]; C[3] }".parse()?;
//! let inputs = reads.image(&active)?;
//! assert!(inputs.is_equal(&"{ P[0]; P[1] }".parse()?)?);
//! # Ok::<(), icosa::Error>(())
//! ```
//!
//! ## Order the iterations
//!
//! In a dependency each arrow goes from **earlier to later**. [`Problem::solve`]
//! returns a checked [`Schedule`] with timestamps and loops. This recurrence
//! runs in decreasing index order.
//!
//! ```
//! use icosa::{Problem, Solver};
//!
//! let problem = Problem::from_dependencies(
//!     "{ A[i] : 0 <= i < 4 }".parse()?,
//!     "{ A[i] -> A[i-1] : i > 0 }".parse()?,
//! )?;
//! let order = problem.solve(&Solver::default())?;
//! assert!(!order.is_parallel(0)?);
//! let source = order.rust()?;
//! # Ok::<(), icosa::Error>(())
//! ```
//!
//! ## Where to start
//!
//! | Task | Entry points |
//! |---|---|
//! | Build [sets and relations](mod@algebra) without strings | [`Builder`], [`Expr`], [`tuple`](fn@algebra::tuple) |
//! | Fix parameters, count or bound points | [`Set::bind`], [`Set::count`], [`Set::cardinality`], [`AxisBounds`](algebra::AxisBounds) |
//! | Compare many sets or relations | [`PreparedComparison`](algebra::PreparedComparison), [`Union`] |
//! | Propagate required points along reads | [`Scope`](algebra::Scope), [`Demand`](algebra::Demand), [`DemandResult`](algebra::DemandResult) |
//! | Choose a [scheduling algorithm](mod@schedule) or check an external order | [`Problem::solve`], [`Schedule::from_map`], [`Times`](schedule::Times) |
//! | Transform a schedule, generate loops or save it | [`Schedule::edit`], [`Schedule::lower`], [`Schedule::to_json`], [`Case`](schedule::Case) |
//! | Prove buffer donations and reuse | [`StorageAnalysis`](schedule::StorageAnalysis), [`Donation::check`](schedule::Donation::check), [`Times::check_reuse`](schedule::Times::check_reuse) |
//! | Limit work or handle a failure | [`Request`], [`runtime::with_budget`], [`Error::name`], [`Limit`] |
//! | Exchange constraints or solve [linear programs](mod@optimization) | [`BasicView`](algebra::BasicView), [`SparseConstraintMatrices`](algebra::SparseConstraintMatrices), [`Polyhedron`], [`Simplex`] |

#[cfg(doctest)]
mod guides {
    #[doc = include_str!("../README.md")]
    mod quick_start {}
    #[doc = include_str!("../docs/algebra.md")]
    mod algebra {}
    #[doc = include_str!("../docs/scheduling.md")]
    mod scheduling {}
    #[doc = include_str!("../docs/replay.md")]
    mod replay {}
    #[doc = include_str!("../docs/storage-proofs.md")]
    mod storage {}
    #[doc = include_str!("../docs/accesses.md")]
    mod accesses {}
    #[doc = include_str!("../docs/configuration.md")]
    mod configuration {}
    #[doc = include_str!("../docs/dynamic-execution.md")]
    mod dynamic_execution {}
}

/// Interchange, expressions, counting and symbolic analysis of integer sets and relations.
pub mod algebra;
mod int;
mod linear;
mod matrix;
mod name;
mod parser;
mod polyhedron;
#[cfg(icosa_diagnostics)]
#[doc(hidden)]
pub mod projection_reference;
pub mod runtime;
pub mod schedule;
mod solver;

/// Exact linear optimization and the underlying matrix and polyhedron types.
pub mod optimization {
    pub use crate::linear::{Optimum, Simplex};
    pub use crate::matrix::Matrix;
    pub use crate::parser::RationalSet;
    pub use crate::polyhedron::{Generators, Polyhedron};
    /// An exact fraction of two [`Int`](crate::Int) values, as linear programs report them.
    pub type Rational = num_rational::Ratio<crate::Int>;
}

pub use algebra::builder::{Builder, Expr};
pub use algebra::shape::{Point, Space};
pub use algebra::space::{Relation, Set};
pub use int::Int;
pub use name::{Name, Values};
pub use runtime::Request;
pub use schedule::dependence::Accesses;
pub use schedule::goals::Goals;
pub use schedule::loops::{Edit, Schedule};
pub use schedule::problem::{Problem, Rule};
pub use schedule::solve::Solver;
pub use solver::Affine;

use algebra::{Closure, Flow, Key, SpaceError, Test, Union};
use optimization::{Matrix, Optimum, Polyhedron, Rational, Simplex};
use runtime::{Cap, FixedCap, Limit, Work};
use schedule::{AffineOptions, Fusion, Kind, OrderFailure, OrderWitness};

/// The result of every fallible operation of this crate.
pub type Result<T> = std::result::Result<T, Error>;

/// Why an operation returned no result. [`Error::name`] gives the category.
/// [`Limit`](Self::Limit), [`Cancelled`](Self::Cancelled) and
/// [`Deadline`](Self::Deadline) leave the question undecided. Only
/// [`Cycle`](Self::Cycle) proves that no schedule exists.
/// [`Exhausted`](Self::Exhausted) applies only to the chosen clock family.
#[derive(Debug, thiserror::Error, PartialEq, Eq)]
#[non_exhaustive]
pub enum Error {
    #[error("request cancelled")]
    Cancelled,
    #[error("request deadline reached")]
    Deadline,
    #[error("invalid input: {0}")]
    Invalid(String),
    #[error("unsupported operation: {0}")]
    Unsupported(&'static str),
    /// A fault of the library. No input should reach it.
    #[error("internal error: {0}")]
    Internal(&'static str),
    #[error("work limit reached: {0}")]
    Limit(#[source] Limit),
    #[error("smallest pool considered reserves {reserved} bytes, exceeding budget of {budget}")]
    MemoryBudget { budget: u128, reserved: u128 },
    #[error("unbounded integer range")]
    Unbounded,
    #[error("missing parameter {0}")]
    Missing(String),
    #[error("no schedule in the selected affine family")]
    Exhausted,
    #[error("cannot extend the selected affine bands within the configured bounds")]
    Stalled,
    #[error("{0}")]
    Violation(Box<OrderWitness>),
    #[error("instance cycle: {}", cycle_text(.0))]
    Cycle(Vec<(Point, Name, Point)>),
}

impl Error {
    pub(crate) const ALLOCATION: Self = Self::Limit(Limit::Allocation);

    pub(crate) const fn cap(cap: Cap) -> Self {
        Self::Limit(Limit::cap(cap))
    }

    /// Whether one of the fixed caps that an operation expects stopped it. Each fallback names
    /// its own caps.
    pub(crate) fn hit_cap(&self, expected: &[Cap]) -> bool {
        matches!(self, Self::Limit(Limit::Cap(FixedCap(cap))) if expected.contains(cap))
    }

    /// The stable name of the category: `stalled`, `limit`, `cycle`, `exhausted`, `unordered`,
    /// `violation`, `cancelled`, `deadline`, `memory_budget`, `unbounded`, `unsupported`,
    /// `internal` or `invalid_input`.
    pub fn name(&self) -> &'static str {
        match self {
            Self::Stalled => "stalled",
            Self::Limit(_) => "limit",
            Self::Cycle(_) => "cycle",
            Self::Exhausted => "exhausted",
            Self::Violation(w) if matches!(w.reason, OrderFailure::Unordered) => "unordered",
            Self::Violation(_) => "violation",
            Self::Cancelled => "cancelled",
            Self::Deadline => "deadline",
            Self::MemoryBudget { .. } => "memory_budget",
            Self::Unbounded => "unbounded",
            Self::Unsupported(_) => "unsupported",
            Self::Internal(_) => "internal",
            Self::Invalid(_) | Self::Missing(_) => "invalid_input",
        }
    }
}

/// The edges of a cycle in traversal order.
fn cycle_text(edges: &[(Point, Name, Point)]) -> String {
    let edges = edges.iter().map(|(before, rule, after)| format!("{before} -> {after} ({rule})"));
    edges.collect::<Vec<_>>().join(", ")
}

impl From<SpaceError> for Error {
    fn from(error: SpaceError) -> Self {
        Self::Invalid(error.to_string())
    }
}

fn invalid(message: impl Into<String>) -> Error {
    Error::Invalid(message.into())
}
