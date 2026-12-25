//! Force the bounded projection of fixed counts and moments, and count its answers.
use crate::{Result, invalid};
use std::cell::RefCell;

/// Outer count and moment calls by the outcome of the bounded projection.
#[derive(Clone, Copy, Default, Debug)]
pub struct Stats {
    pub bounded: usize,
    pub unbounded: usize,
    /// Calls that the projection does not accept, such as unions.
    pub excluded: usize,
}

#[derive(Default)]
struct Trial {
    stats: Stats,
    inside: bool,
}

thread_local! {
    static TRIAL: RefCell<Option<Trial>> = const { RefCell::new(None) };
}

struct Scope;
impl Drop for Scope {
    fn drop(&mut self) {
        TRIAL.take();
    }
}

/// Force eligible outer count and moment calls on this thread.
pub fn measure<T>(op: impl FnOnce() -> Result<T>) -> Result<(T, Stats)> {
    if TRIAL.with_borrow(Option::is_some) {
        return Err(invalid("nested projection trial"));
    }
    TRIAL.set(Some(Trial::default()));
    let _scope = Scope;
    let result = op()?;
    Ok((result, TRIAL.take().unwrap().stats))
}

pub(crate) fn record(update: impl FnOnce(&mut Stats)) {
    TRIAL.with_borrow_mut(|state| {
        if let Some(trial) = state {
            update(&mut trial.stats);
        }
    });
}

pub(crate) struct Outer;
impl Drop for Outer {
    fn drop(&mut self) {
        TRIAL.with_borrow_mut(|state| state.as_mut().unwrap().inside = false);
    }
}

pub(crate) fn enter() -> Option<Outer> {
    TRIAL.with_borrow_mut(|state| {
        let trial = state.as_mut()?;
        if trial.inside {
            return None;
        }
        trial.inside = true;
        Some(Outer)
    })
}
