//! Named constraints, checked schedules, finite plans and loop generation.
//!
//! - [`Problem::solve`] returns a checked [`Schedule`] of a [`Solver`].
//! - For an external schedule, use [`Schedule::from_map`] with timestamps,
//!   [`Schedule::new`] with levels or [`Problem::check_order`] with a strict partial order.
//! - [`Schedule::edit`] splits, tiles and interchanges levels. [`Schedule::lower`] returns
//!   loops and [`Schedule::rust`] prints them.
//! - To investigate a stall, use [`Problem::analyze_cycle`] to look for an
//!   instance cycle. [`Case`] saves a solve for replay in Rust, Python or the CLI.
//!
//! - [`memory`] assigns reusable slots to a finite plan.
//! - [`retention`] measures live storage under a supplied clock and layout.
//! - [`objectives`] ranks schedules over a bounded parameter context.
mod dependence;
pub use dependence::{Accesses, Dependences, conditional, reduction};
mod diagnostics;
pub use diagnostics::{Conflict, ConflictKind, CycleAnalysis, CycleProof};
mod execution;
pub mod explain;
mod goals;
pub use goals::Goals;
use goals::order;
mod loops;
pub mod memory;
pub use execution::{objectives, timeline};
pub use loops::{
    Anchor, Band, Clock, Edit, Entry, Fork, Level, LoopIndex, LoopNode, LoopRange, Mark, Notes,
    OrderFailure, OrderWitness, Rewrite, Schedule, Split, Times, Transformation, rust,
};
mod pluto;
pub use pluto::{Fusion, Hyperplane, Pluto};
mod prepared;
pub use prepared::{
    Donation, DonationCheck, Reuse, ReuseCheck, StorageAnalysis, last_reader_orders,
};
mod problem;
pub use problem::{DependenceWitness, Kind, Problem, Rule};
use problem::{inside, required, scoped};
pub mod retention;
mod search;
pub use search::{ClockChange, SharedCache, SharedOptions};
mod solve;
pub use solve::{Case, Solver};
mod text;
mod trace;
pub use trace::{CheckedPlan, Observation, Plan, Step};
