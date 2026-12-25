//! Scoped instrumentation for comparing fixed projection algorithms.
pub use crate::polyhedron::trial::{Probe, replay};
use crate::{Int, Request, Result, invalid};
use std::cell::RefCell;

#[derive(Default, Debug, serde::Serialize)]
pub struct Stats {
    pub failed_phase: Option<&'static str>,
    pub bounded: usize,
    pub unbounded: usize,
    pub excluded: usize,
    pub hidden: usize,
    pub height_filters: usize,
    #[serde(serialize_with = "strings")]
    pub offset: Vec<Int>,
    #[serde(serialize_with = "strings")]
    pub row_gcd: Vec<Int>,
    pub bases: usize,
    pub pairs: usize,
    pub prefixes: usize,
    pub occupied: usize,
    pub scores: usize,
    pub chambers: usize,
    pub thin: usize,
    pub guards: usize,
    pub searches: usize,
    pub hidden_rows: usize,
    pub products: usize,
    pub matches: usize,
    pub term_pairs: usize,
    pub scanned_keys: usize,
    pub point_lookups: usize,
    pub shifts: usize,
    pub peak_terms: usize,
    pub max_inverse_bits: u64,
    #[serde(serialize_with = "strings")]
    pub collisions: Vec<Int>,
    #[serde(serialize_with = "strings")]
    pub height_sums: Vec<Int>,
    #[serde(serialize_with = "strings")]
    pub raw_moments: Vec<Int>,
}

fn strings<S: serde::Serializer>(
    values: &[Int],
    serializer: S,
) -> std::result::Result<S::Ok, S::Error> {
    serializer.collect_seq(values.iter().map(ToString::to_string))
}

#[derive(Default)]
struct Trial {
    stats: Stats,
    inside: bool,
    passive: bool,
    cancel: Option<Request>,
    check: bool,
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

fn run<T>(trial: Trial, op: impl FnOnce() -> Result<T>) -> Result<(T, Stats)> {
    if TRIAL.with_borrow(Option::is_some) {
        return Err(invalid("nested projection trial"));
    }
    TRIAL.set(Some(trial));
    let _scope = Scope;
    let result = op()?;
    Ok((result, TRIAL.take().unwrap().stats))
}

/// Force eligible outer count and moment calls on this thread.
pub fn measure<T>(op: impl FnOnce() -> Result<T>) -> Result<(T, Stats)> {
    run(Trial::default(), op)
}

/// Record ordinary calls on this thread without changing their route.
pub fn observe<T>(op: impl FnOnce() -> Result<T>) -> Result<(T, Stats)> {
    run(Trial { passive: true, ..Trial::default() }, op)
}

/// Compare the scalar count with a singular specialization as well.
pub fn cross_check<T>(op: impl FnOnce() -> Result<T>) -> Result<(T, Stats)> {
    run(Trial { check: true, ..Trial::default() }, op)
}

pub(crate) fn checking() -> bool {
    TRIAL.with_borrow(|s| s.as_ref().is_some_and(|t| t.check))
}

/// Activate a fresh request and cancel at the first basis reduction step.
pub fn cancel_during_reduction<T>(request: &Request, op: impl FnOnce() -> Result<T>) -> Result<T> {
    run(Trial { cancel: Some(request.clone()), ..Trial::default() }, || request.run(op))
        .map(|p| p.0)
}

pub(crate) fn reduction_step() {
    if let Some(request) = TRIAL.with_borrow_mut(|trial| trial.as_mut()?.cancel.take()) {
        request.cancel();
    }
}

pub(crate) fn record(update: impl FnOnce(&mut Stats)) {
    TRIAL.with_borrow_mut(|state| {
        if let Some(trial) = state {
            update(&mut trial.stats);
        }
    });
}

pub(crate) fn phase<T>(name: &'static str, result: Result<T>) -> Result<T> {
    result.inspect_err(|_| {
        record(|s| {
            s.failed_phase.get_or_insert(name);
        });
    })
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
        if trial.inside || trial.passive {
            return None;
        }
        trial.inside = true;
        Some(Outer)
    })
}
