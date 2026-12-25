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
//! | Build [sets and relations](mod@algebra) without strings | [`Builder`], [`Expr`], [`tuple`](fn@tuple) |
//! | Fix parameters, count or bound points | [`Set::bind`], [`Set::count`], [`Set::cardinality`], [`AxisBounds`] |
//! | Compare many sets or relations | [`PreparedComparison`], [`Union`] |
//! | Propagate required points along reads | [`Scope`], [`Demand`], [`DemandResult`] |
//! | Choose a [scheduling algorithm](mod@schedule) or check an external order | [`Problem::solve`], [`Schedule::from_map`], [`Times`] |
//! | Transform a schedule, generate loops or save it | [`Schedule::edit`], [`Schedule::lower`], [`Schedule::to_json`], [`Case`] |
//! | Prove buffer donations and reuse | [`StorageAnalysis`], [`Donation::check`], [`Times::check_reuse`] |
//! | Limit work or handle a failure | [`Request`], [`runtime::with_budget`], [`Error::name`], [`LimitReason`] |
//! | Exchange constraints or solve [linear programs](mod@optimization) | [`BasicView`], [`SparseConstraintMatrices`], [`Polyhedron`], [`Simplex`] |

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
    #[doc = include_str!("../docs/memory.md")]
    mod memory {}
    #[doc = include_str!("../docs/retention.md")]
    mod retention {}
}

/// Integer sets, relations, expressions, interchange and symbolic analysis.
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
pub use runtime::{Context, Request, Work};
pub mod runtime;
pub mod schedule;
mod solver;

/// Exact linear optimization and the underlying matrix and polyhedron types.
pub mod optimization {
    pub use crate::{Generators, Matrix, Optimum, Polyhedron, RationalSet, Simplex};
}

pub use algebra::{
    AxisBounds, BasicPiece, BasicView, Builder, Closure, Condition, Demand, DemandResult,
    DemandStatus, Dim, Expr, FiberStride, Floor, Flow, Key, LinearForm, MatrixLimits,
    ParametricVertex, Piece, Piecewise, PiecewisePolynomial, Point, Polynomial, Predicate,
    PreparedComparison, QuasiFold, QuasiPolynomial, Relation, Scope, Set, Space, SpaceError,
    SparseConstraintMatrices, Stride, Tuple, Union, Wrapped, set, tuple,
};
pub use int::{Int, OutOfRange};
pub use linear::{Optimum, Simplex};
pub use matrix::Matrix;
pub use name::{Name, Values};
pub use parser::RationalSet;
pub use polyhedron::{Generators, Polyhedron};
pub use schedule::{
    Accesses, Case, Dependences, Donation, DonationCheck, Edit, Fork, Fusion, Goals, Hyperplane,
    Kind, Level, LoopIndex, LoopNode, LoopRange, Notes, OrderFailure, OrderWitness, Pluto, Problem,
    Reuse, ReuseCheck, Rewrite, Rule, Schedule, SharedOptions, Solver, Split, StorageAnalysis,
    Times, last_reader_orders,
};
pub use solver::{Affine, Test};
/// An exact fraction of two [`Int`] values, as linear programs report them.
pub type Rational = num_rational::Ratio<Int>;
/// The result of every fallible operation of this crate.
pub type Result<T> = std::result::Result<T, Error>;

/// The resource that stopped an operation before it could decide the result.
/// A request shares its work allowance across all solver retries.
///
/// [`RequestWork`](Self::RequestWork), [`Workspace`](Self::Workspace) and
/// [`Allocation`](Self::Allocation) are resources of the whole request. No
/// set or relation operation absorbs them. Every fusion mode but
/// [`Fusion::Joint`] can answer a workspace limit with components.
/// Every other reason names a fixed cap of one algorithm or a limit passed as
/// an argument. An operation may absorb the caps it expects and try another
/// proof, so such a reason reaches the caller only when no alternative remains.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, thiserror::Error)]
#[non_exhaustive]
pub enum LimitReason {
    #[error("request work")]
    RequestWork,
    #[error("constant size")]
    ConstantSize,
    #[error("points")]
    Points,
    #[error("scan range")]
    ScanRange,
    #[error("matrix pieces")]
    MatrixPieces,
    #[error("matrix cells")]
    MatrixCells,
    #[error("Presburger expansion")]
    PresburgerExpansion,
    #[error("endpoint comparisons")]
    EndpointComparisons,
    #[error("simplex pivots")]
    SimplexPivots,
    #[error("integer branches")]
    IntegerBranches,
    #[error("integer improvements")]
    IntegerImprovements,
    #[error("parametric simplex")]
    ParametricSimplex,
    #[error("parametric cuts")]
    ParametricCuts,
    #[error("extreme rays")]
    ExtremeRays,
    #[error("counting residues")]
    CountingResidues,
    #[error("reachability frontier")]
    ReachabilityFrontier,
    #[error("clock feasibility checks")]
    ClockFeasibilityChecks,
    #[error("execution clocks")]
    ExecutionClocks,
    #[error("component directions")]
    ComponentDirections,
    #[error("component recursion")]
    ComponentRecursion,
    #[error("affine rows")]
    AffineRows,
    #[error("affine rank branches")]
    AffineRankBranches,
    /// Additional dense solver storage would exceed the available bytes.
    #[error("solver workspace (requested {requested} bytes, {available} available)")]
    Workspace { requested: usize, available: usize },
    #[error("solver allocation")]
    Allocation,
    #[error("schedule coefficient width")]
    ScheduleCoefficientWidth,
    #[error("generated i128 constant")]
    GeneratedI128Constant,
}

impl LimitReason {
    /// Whether the whole request ran out of work, workspace or memory. No proof
    /// or fallback of the algebra may turn such a limit into another answer.
    pub(crate) const fn is_request_resource(self) -> bool {
        matches!(self, Self::RequestWork | Self::Workspace { .. } | Self::Allocation)
    }
}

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
    Limit(#[source] LimitReason),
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
    #[error("{rule} requires {before} before {after} at {parameters:?}")]
    Violation {
        rule: Name,
        before: Box<Point>,
        after: Box<Point>,
        parameters: Values,
        unordered: bool,
    },
    #[error("instance cycle: {}", cycle_text(.0))]
    Cycle(Vec<(Point, Name, Point)>),
}

impl Error {
    pub(crate) const ALLOCATION: Self = Self::Limit(LimitReason::Allocation);

    /// Whether one of the fixed caps that an operation expects stopped it.
    /// Each fallback names its own caps. Cancellation, deadlines, invalid
    /// input and the resources of the request never match, even when listed.
    pub(crate) fn hit_cap(&self, expected: &[LimitReason]) -> bool {
        matches!(self, Self::Limit(reason)
            if !reason.is_request_resource() && expected.contains(reason))
    }

    /// The stable name of the category: `stalled`, `limit`, `cycle`, `exhausted`, `unordered`,
    /// `violation`, `cancelled`, `deadline`, `memory_budget`, `unbounded`, `unsupported`,
    /// `internal` or `invalid_input`.
    pub const fn name(&self) -> &'static str {
        match self {
            Self::Stalled => "stalled",
            Self::Limit(_) => "limit",
            Self::Cycle(_) => "cycle",
            Self::Exhausted => "exhausted",
            Self::Violation { unordered: true, .. } => "unordered",
            Self::Violation { unordered: false, .. } => "violation",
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
