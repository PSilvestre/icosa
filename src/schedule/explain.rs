//! Observe a solve without changing its search, budget or error.
use crate::schedule::DependenceWitness;
use crate::{Error, Name, Request, Result};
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
        let DependenceWitness { rule, before, after, parameters } = &self.witness;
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
    /// The main route: `directions` places fixed slopes, `model` searches the coefficients,
    /// `scalar` separates statements before their loops and `clocks` tries the listed slopes
    /// of a shared clock.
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

/// The report of the operation that runs under `request`.
struct Recording {
    request: Request,
    /// A recorded solve is running, and the solves that it starts are its own.
    open: bool,
    report: Explanation,
}

impl Recording {
    /// A waiting worker can execute a job of another request.
    fn active(&self) -> bool {
        self.request.is_active()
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

/// A recorded solve. Later solves are recorded again after it, also after a panic.
struct Open;

impl Drop for Open {
    fn drop(&mut self) {
        REPORT.with_borrow_mut(|report| {
            if let Some(current) = report {
                current.open = false;
            }
        });
    }
}

impl Explanation {
    /// Run `operation` under `request` and observe its last solve on this thread. To use a
    /// worker pool, call this inside [`Context::run`](crate::runtime::Context::run). As in
    /// [`Request::run`], `operation` cannot start a request itself.
    ///
    /// ```
    /// use icosa::{Problem, Request, Solver, schedule::explain::Explanation};
    /// let problem: Problem = "domain = { A[i] : 0 <= i < 4 }
    ///     next = { A[i] -> A[i+1] }".parse()?;
    /// let request = Request::default();
    /// let (schedule, report) =
    ///     Explanation::run(&request, || problem.solve(&Solver::default()));
    /// schedule?;
    /// assert_eq!((report.solver, report.outcome), (Some("pluto"), "checked"));
    /// # Ok::<(), icosa::Error>(())
    /// ```
    pub fn run<T>(request: &Request, operation: impl FnOnce() -> Result<T>) -> (Result<T>, Self) {
        let report = Self::default();
        let recording = Recording { request: request.clone(), open: false, report };
        let _restore = Restore(REPORT.replace(Some(recording)));
        let result = request.run(operation);
        let mut report = REPORT.take().expect("every solve restores the report").report;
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

/// Every affine search tries fixed directions before it chooses another route.
const FIRST_ROUTE: &str = "directions";

impl Attempt {
    fn start(request: &Request, solver: &'static str, strategy: &'static str, merge: bool) -> Self {
        Self { solver, strategy, merge, work: request.total(), ..Self::default() }
    }

    fn finish(&mut self, request: &Request, error: Option<&Error>) {
        // The last phase can close before the search returns a prior limit.
        if !self.outcome.is_empty() {
            return;
        }
        self.work = request.total() - self.work;
        self.peak_workspace_bytes = request.peak_workspace_bytes();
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
    let Some(mut recording) = REPORT.take() else { return solve() };
    // A diagnostic ranking is internal, even inside a recorded solve.
    let Some(solver) = solver.filter(|_| recording.active() && !recording.open) else {
        let _restore = Restore(Some(recording));
        return solve();
    };
    let request = &recording.request;
    let first = match solver {
        "auto" => Attempt::start(request, "pluto", FIRST_ROUTE, true),
        "shared" => Attempt::start(request, solver, "clocks", false),
        _ => Attempt::start(request, solver, FIRST_ROUTE, true),
    };
    recording.open = true;
    recording.report =
        Explanation { solver: Some(solver), attempts: vec![first], ..Explanation::default() };
    REPORT.set(Some(recording));
    let _open = Open;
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
        if let Some(Recording { request, report, .. }) = report
            && let Some(last) = report.attempts.last_mut()
        {
            last.finish(request, error);
            let attempt = match next {
                Next::Route(strategy, merge) => {
                    Attempt::start(request, last.solver, strategy, merge)
                }
                Next::Solver(solver) => Attempt::start(request, solver, FIRST_ROUTE, true),
                Next::Done => return,
            };
            report.attempts.push(attempt);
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
