//! Named constraints, checked schedules, finite plans and loop generation.
//!
//! - [`Problem::solve`] returns a checked [`Schedule`] of a [`Solver`].
//! - For an external schedule, use [`Schedule::from_map`] with timestamps,
//!   [`Schedule::new`] with levels or [`Problem::check_order`] with a strict partial order.
//! - [`Schedule::edit`] splits, tiles and interchanges levels. [`Schedule::lower`] returns
//!   loops and [`Schedule::rust`] prints them.
//! - To investigate a stall, use [`Problem::analyze_cycle`] to look for an
//!   instance cycle. [`Case`] saves a solve for replay in Rust, Python or the CLI.
pub(crate) mod dependence;
pub use dependence::{Bound, Dependences, conditional, reduction};
mod diagnostics;
pub use diagnostics::{Conflict, ConflictKind, CycleAnalysis, CycleProof};
pub mod explain;
pub(crate) mod goals;
pub(crate) use goals::Goals;
pub use goals::SoftGoal;
use goals::order;
pub(crate) mod loops;
pub use loops::{
    Anchor, Band, Callbacks, Clock, Entry, Fork, Form, Indices, Kernel, Level, LoopIndex, LoopNode,
    LoopRange, Loops, Mark, Need, Notes, Rewrite, Shape, Times, outline, rust,
};
pub(crate) use loops::{Edit, Schedule};
mod pluto;
pub use pluto::{AffineOptions, Fusion, Hyperplane};
mod prepared;
pub use prepared::{
    Donation, DonationCheck, Reuse, ReuseCheck, StorageAnalysis, last_reader_orders,
};
pub(crate) mod problem;
pub use problem::{DependenceWitness, Kind, OrderFailure, OrderWitness};
pub(crate) use problem::{Problem, Rule};
use problem::{inside, required, scoped};
mod search;
pub use search::{ClockChange, SharedCache, SharedOptions};
pub(crate) mod solve;
pub use solve::Case;
pub(crate) use solve::Solver;
mod text;
mod trace;
pub use trace::{CheckedPlan, Observation, Plan, Step};
