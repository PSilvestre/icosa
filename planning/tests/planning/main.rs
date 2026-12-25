mod execution;
mod lifetimes;
mod memory;
#[path = "../../../tests/support/problems.rs"]
mod problems;
mod replay;

use problems::{controlled, nm, rel, shared};
