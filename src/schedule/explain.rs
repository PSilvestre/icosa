//! Observe a solve without changing its search, budget or error.
use crate::schedule::DependenceWitness;
use crate::{Error, Name, Result, runtime};
use serde::ser::{Serialize, SerializeStruct, Serializer};
use std::cell::RefCell;
use std::collections::BTreeSet;

/// One strict rule between original statement spaces.
#[derive(Debug, serde::Serialize)]
pub struct Dependency {
    pub rule: Name,
    pub before: Name,
    pub after: Name,
}

/// One strict pair separated for the first time on this row.
#[derive(Debug)]
pub struct Carried {
    pub row: usize,
    pub witness: DependenceWitness,
}

/// The fields of the witness stand beside the row. Points and integers are text.
impl Serialize for Carried {
    fn serialize<S: Serializer>(&self, out: S) -> std::result::Result<S::Ok, S::Error> {
        let DependenceWitness { rule, before, after, parameters, .. } = &self.witness;
        let mut fields = out.serialize_struct("Carried", 5)?;
        fields.serialize_field("row", &self.row)?;
        fields.serialize_field("rule", rule)?;
        fields.serialize_field("before", &before.to_string())?;
        fields.serialize_field("after", &after.to_string())?;
        fields.serialize_field("parameters", parameters)?;
        fields.end()
    }
}

/// A search phase up to its result or the next fallback. Work includes
/// preparatory heuristics and other components visited during that phase.
#[derive(Debug, Default, serde::Serialize)]
pub struct Attempt {
    /// Concrete solver running this phase, including under the automatic policy.
    pub solver: &'static str,
    /// The main route: `directions` places fixed slopes, `model` searches the coefficients
    /// and `scalar` separates statements before their loops.
    pub strategy: &'static str,
    /// Allow a common inner order across outer iterations.
    pub merge: bool,
    /// Rows of the resulting schedule or the local prefix at a stall.
    pub rows: usize,
    pub outcome: &'static str,
    pub reason: Option<String>,
    /// Work charged to the current request during this attempt.
    pub work: usize,
    /// High-water mark of the entire request at the end of this attempt.
    pub peak_workspace_bytes: usize,
    /// Strict links still under consideration. Their joint necessity and
    /// individual feasibility have not been independently checked.
    pub remaining: Vec<Dependency>,
}

/// Search evidence from one call. The original result is authoritative.
#[derive(Debug, Default, serde::Serialize)]
pub struct Explanation {
    /// Requested policy, set when the call enters a scheduler.
    pub solver: Option<&'static str>,
    pub outcome: &'static str,
    pub detail: Option<String>,
    pub attempts: Vec<Attempt>,
    /// Present only for requested parallelism proofs.
    pub carried: Vec<Carried>,
}

// A waiting worker can execute other jobs. Bind the report to the
// runtime scope that enters synthesis, which may be inside Request::run.
#[derive(Default)]
struct Recording {
    depth: usize,
    report: Explanation,
}

impl Recording {
    fn active(&self) -> bool {
        self.report.solver.is_none() || self.depth == runtime::scope_depth()
    }
}

thread_local! {
    static REPORT: RefCell<Option<Recording>> = const { RefCell::new(None) };
}

struct Restore(Option<Recording>);

impl Drop for Restore {
    fn drop(&mut self) {
        REPORT.set(self.0.take());
    }
}

impl Explanation {
    /// Observe one solve or replay on this thread. When using a worker
    /// pool, call this inside `Context::run`. Counters require a request.
    pub fn run<T>(operation: impl FnOnce() -> Result<T>) -> (Result<T>, Self) {
        let _restore = Restore(REPORT.replace(Some(Recording::default())));
        let result = operation();
        let mut report = REPORT.take().unwrap().report;
        let error = result.as_ref().err();
        report.outcome = error.map_or("checked", Error::name);
        report.detail = error.map(ToString::to_string);
        (result, report)
    }
}

pub(super) fn record_carried(row: usize, witness: impl FnOnce() -> DependenceWitness) {
    REPORT.with_borrow_mut(|report| {
        if let Some(current) = report
            && current.active()
        {
            current.report.carried.push(Carried { row, witness: witness() });
        }
    });
}

fn update(f: impl FnOnce(&mut Attempt)) {
    REPORT.with_borrow_mut(|report| {
        if let Some(last) = report.as_mut().and_then(|r| r.report.attempts.last_mut()) {
            f(last);
        }
    });
}

/// Every search tries fixed directions before it chooses another route.
const FIRST_ROUTE: &str = "directions";

impl Attempt {
    fn start(solver: &'static str, strategy: &'static str, merge: bool) -> Self {
        Self { solver, strategy, merge, work: runtime::snapshot().0, ..Self::default() }
    }

    fn finish(&mut self, error: Option<&Error>) {
        // The last phase can close before the search returns a prior limit.
        if !self.outcome.is_empty() {
            return;
        }
        let (total, peak) = runtime::snapshot();
        self.work = total.saturating_sub(self.work);
        self.peak_workspace_bytes = peak;
        self.outcome = error.map_or("candidate", Error::name);
        if !matches!(error, Some(Error::Stalled)) || self.reason.is_none() {
            self.reason = error.map(ToString::to_string);
            self.remaining.clear();
        }
    }
}

/// Record `solve` under the name of its [`Solver`](super::Solver), or nothing without one.
pub(super) fn search<T>(
    solver: Option<&'static str>,
    solve: impl FnOnce() -> Result<T>,
) -> Result<T> {
    let Some(previous) = REPORT.take() else { return solve() };
    // A diagnostic ranking is internal, even inside a recorded solve.
    let Some(solver) = solver.filter(|_| previous.active()) else {
        let _restore = Restore(Some(previous));
        return solve();
    };
    let first = if solver == "auto" { "pluto" } else { solver };
    REPORT.set(Some(Recording {
        depth: runtime::scope_depth(),
        report: Explanation {
            solver: Some(solver),
            attempts: vec![Attempt::start(first, FIRST_ROUTE, solver != "shared")],
            ..Explanation::default()
        },
    }));
    let result = solve();
    transition(result.as_ref().err(), Next::Done);
    result
}

pub(super) fn route(strategy: &'static str) {
    update(|last| last.strategy = strategy);
}

pub(super) fn rows(count: usize) {
    update(|last| last.rows = count);
}

#[derive(Clone, Copy)]
pub(super) enum Next {
    Route(&'static str, bool),
    Solver(&'static str),
    Done,
}

pub(super) fn transition(error: Option<&Error>, next: Next) {
    REPORT.with_borrow_mut(|report| {
        if let Some(current) = report
            && let Some(last) = current.report.attempts.last_mut()
        {
            last.finish(error);
            let attempt = match next {
                Next::Route(strategy, merge) => Attempt::start(last.solver, strategy, merge),
                Next::Solver(solver) => Attempt::start(solver, FIRST_ROUTE, true),
                Next::Done => return,
            };
            current.report.attempts.push(attempt);
        }
    });
}

pub(super) fn stalled(reason: &'static str, links: impl Iterator<Item = [Name; 3]>) -> Error {
    update(|last| {
        last.reason = Some(reason.into());
        last.remaining = links
            .collect::<BTreeSet<_>>()
            .into_iter()
            .map(|[rule, before, after]| Dependency { rule, before, after })
            .collect();
    });
    Error::Stalled
}
