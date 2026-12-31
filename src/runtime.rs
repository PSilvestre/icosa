//! Worker pools, deterministic batches and cooperative request limits.
//!
//! Use a [`Request`] for a whole operation, [`with_budget`] for an optional
//! step inside it, and [`Context`] to choose the worker pool. A limit can
//! leave a question undecided. Propagate that error to the caller.
//!
//! ```
//! use icosa::{Request, Set, Values};
//!
//! let points: Set = "{ A[i] : 0 <= i < 10 }".parse()?;
//! let request = Request::new(Some(10_000), None);
//! let n = request.run(|| points.count(&Values::new()))?;
//! assert_eq!(n, 10.into());
//! println!("{} work units", request.total());
//! # Ok::<(), icosa::Error>(())
//! ```
use crate::{Error, Int, Result, invalid};
#[cfg(feature = "parallel")]
use rayon::prelude::*;
use std::{
    cell::RefCell,
    sync::{
        Arc,
        atomic::{AtomicBool, AtomicUsize, Ordering::Relaxed},
    },
    time::{Duration, Instant},
};

// Keep the array length and the contiguous discriminants in lockstep.
macro_rules! work_events {
    ($($(#[$doc:meta])* $event:ident => $name:literal,)+) => {
        /// One work unit per event. Counts include failed attempts and retries.
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        pub enum Work {
            $($(#[$doc])* $event,)+
        }

        const COUNTERS: &[(Work, &str)] = &[$((Work::$event, $name)),+];
        const EVENTS: usize = COUNTERS.len();
    };
}

work_events! {
    Pivot => "pivots",
    Cut => "cuts",
    IntegerNode => "integer_nodes",
    AffineNode => "affine_nodes",
    Direction => "directions",
    Feasibility => "feasibility",
    Sample => "samples",
    Distance => "distances",
    Elimination => "eliminations",
    Region => "regions",
    Scan => "scans",
    /// One event of a loop outside this crate, for its own [`charge`] calls.
    Caller => "caller",
    Refinement => "refinements",
    ScalarFallback => "scalar_fallbacks",
    /// One started block of 64 input bytes passed to the lexer.
    Parse => "parse",
    /// One full block of 32 tests in a conjunction or comparison expansion.
    Expansion => "expansion",
    /// One started block of 256 logical cells per exported piece, minimum one.
    MatrixExport => "matrix_export",
    /// One full block of 32 structural visits in a traversal. Visits include
    /// tuple-space lookups, candidate pairs, polynomial terms and graph vertices or edges,
    /// even when there are no constraints to solve.
    Traversal => "traversal",
}

#[derive(Default, Debug)]
struct State {
    started: AtomicBool,
    cancelled: AtomicBool,
    exhausted: AtomicBool,
    deadline: Option<Instant>,
    limit: Option<usize>,
    /// Whether nobody reads the counters, so that they can depend on the workers.
    uncounted: bool,
    total: AtomicUsize,
    counts: [AtomicUsize; EVENTS],
    workspace: Usage,
}

#[derive(Debug)]
struct Allowance {
    end: usize,
    exhausted: AtomicBool,
}

/// One invocation, including all nested library operations. Clones share
/// cancellation, statistics and limits. Keep a clone to interrupt running work.
#[derive(Default, Clone, Debug)]
pub struct Request {
    state: Arc<State>,
    local: Option<Arc<Allowance>>,
}

impl Request {
    fn restriction(&self) -> (Option<usize>, &AtomicBool) {
        match &self.local {
            Some(local) => (Some(local.end), &local.exhausted),
            None => (self.state.limit, &self.state.exhausted),
        }
    }

    fn check(&self) -> Result<()> {
        if self.state.cancelled.load(Relaxed) {
            Err(Error::Cancelled)
        } else if self.state.deadline.is_some_and(|d| Instant::now() >= d) {
            Err(Error::Deadline)
        } else if self.state.exhausted.load(Relaxed)
            || self.local.as_ref().is_some_and(|local| local.exhausted.load(Relaxed))
        {
            Err(Error::Limit(Limit::Work))
        } else {
            Ok(())
        }
    }

    fn charge(&self, work: Work, units: usize) -> Result<()> {
        self.check()?;
        // Reserve a whole batch in one update. Even a failed reservation
        // accounts for exactly the remaining allowance, including under Rayon.
        let (limit, exhausted) = self.restriction();
        let cap = limit.unwrap_or(usize::MAX);
        let reserve = |n| units.min(cap.saturating_sub(n));
        let before = self.state.total.update(Relaxed, Relaxed, |n| n + reserve(n));
        let used = reserve(before);
        self.state.counts[work as usize].fetch_add(used, Relaxed);
        if used < units {
            exhausted.store(true, Relaxed);
            return Err(Error::Limit(Limit::Work));
        }
        Ok(())
    }

    /// Set a total work allowance and a timeout. Each `None` leaves that
    /// resource unrestricted. Use [`Request::default`] to collect counters
    /// without imposing either limit.
    ///
    /// The timeout starts here, not in [`run`](Self::run), so it includes the wait for a
    /// worker pool. A zero timeout has already passed. One beyond the range of the clock never
    /// passes.
    pub fn new(limit: Option<usize>, timeout: Option<Duration>) -> Self {
        let deadline = timeout.and_then(|timeout| Instant::now().checked_add(timeout));
        let state = State { deadline, limit, ..State::default() };
        Self { state: Arc::new(state), ..Self::default() }
    }

    /// A request that only cancels. Its searches can probe candidates in parallel, as
    /// without a request, so its counters depend on the workers.
    pub fn uncounted() -> Self {
        let state = State { uncounted: true, ..State::default() };
        Self { state: Arc::new(state), ..Self::default() }
    }

    /// Set the maximum live bytes of the workspace account, for this request and
    /// its clones. `None` restores the default of 128 MiB. Retries and workers
    /// share the account. It covers:
    ///
    /// - The coefficient rows and simplex tables of an affine scheduler,
    ///   including branch copies.
    /// - Counts, sums and bounds of counts: cones, hulls, moment tables, shared
    ///   floors and the values of an evaluation.
    /// - The arrays that a caller declares with [`Workspace`].
    ///
    /// Nothing else counts toward the limit or reports
    /// [`Limit::Workspace`]: not the other set and relation operations,
    /// [`crate::Simplex::new`], [`crate::Polyhedron::simplex`], the terms of
    /// polynomials or the heap digits of large integers. Bound those with a work allowance or a deadline.
    #[must_use]
    pub fn with_workspace_limit(self, bytes: impl Into<Option<usize>>) -> Self {
        self.state.workspace.set_limit(bytes.into());
        self
    }

    /// Explicit byte allowance, or `None` for the default.
    pub fn workspace_limit(&self) -> Option<usize> {
        self.state.workspace.limit()
    }

    /// Largest simultaneous reservation in bytes, including failed attempts.
    /// Zero when nothing that the [account](Self::with_workspace_limit) covers ran.
    pub fn peak_workspace_bytes(&self) -> usize {
        self.state.workspace.peak.load(Relaxed)
    }
    /// Configured work allowance, independent of the amount already spent.
    pub fn limit(&self) -> Option<usize> {
        self.state.limit
    }
    pub fn cancel(&self) {
        self.state.cancelled.store(true, Relaxed);
    }
    pub fn total(&self) -> usize {
        self.state.total.load(Relaxed)
    }
    pub fn count(&self, work: Work) -> usize {
        self.state.counts[work as usize].load(Relaxed)
    }
    /// Named work counters, including events with zero occurrences.
    pub fn counts(&self) -> impl Iterator<Item = (&'static str, usize)> + '_ {
        COUNTERS.iter().map(|&(work, name)| (name, self.count(work)))
    }
    /// Run once, optionally inside `Context::run`. Checks are cooperative.
    ///
    /// The request is active on the calling thread until `operation` returns.
    /// [`Context::run`] and the worker jobs of this crate carry it along.
    /// A thread or pool job that `operation` starts itself runs without it,
    /// so its work is neither counted, limited nor cancelled. The same holds
    /// for a future resumed outside the closure. Enter the request on the
    /// thread that calls the library.
    ///
    /// Under a request, a search for the first witness visits its candidates
    /// in order on one thread, so the charged work is reproducible. The same
    /// search without a request, or under [`Request::uncounted`], can probe
    /// candidates in parallel.
    pub fn run<T>(&self, operation: impl FnOnce() -> Result<T>) -> Result<T> {
        if active() || self.state.started.swap(true, Relaxed) {
            return Err(invalid("requests cannot be nested or reused"));
        }
        self.check()?;
        let result = scope(Some(self.clone()), operation);
        self.check()?;
        result
    }

    /// Whether this request, or a local allowance of it, is active on this thread.
    pub(crate) fn is_active(&self) -> bool {
        ACTIVE.with_borrow(|active| {
            active.as_ref().is_some_and(|active| Arc::ptr_eq(&active.state, &self.state))
        })
    }
}

thread_local! {
    static ACTIVE: RefCell<Option<Request>> = const { RefCell::new(None) };
}

pub(crate) fn region() -> Result<()> {
    charge(Work::Region, 1)
}

/// Count work of a caller's own loop toward the active [`Request`], if any. Fails once the
/// request is cancelled, late or out of work. Zero units only check that.
///
/// ```
/// use icosa::{Error, Request, runtime::{Limit, Work, charge}};
///
/// let request = Request::new(Some(10), None);
/// let result = request.run(|| (0..4).try_for_each(|_| charge(Work::Caller, 3)));
/// assert_eq!(result, Err(Error::Limit(Limit::Work)));
/// assert_eq!(request.count(Work::Caller), 10);
/// ```
pub fn charge(work: Work, units: usize) -> Result<()> {
    ACTIVE.with_borrow(|r| r.as_ref().map_or(Ok(()), |r| r.charge(work, units)))
}

/// Poll cancellation and the deadline without consuming the allowance.
pub(crate) fn check() -> Result<()> {
    ACTIVE.with_borrow(|r| r.as_ref().map_or(Ok(()), Request::check))
}

/// Try an operation with a local allowance of Icosa work units.
///
/// `Ok(None)` means this allowance ran out. An enclosing [`Request`] still
/// accounts for all work, including failed attempts. Its limit takes
/// precedence on a tie. Cancellation, deadlines, workspace limits and
/// other errors propagate. No enclosing request is required, and none can
/// start inside `operation`.
///
/// Checks are cooperative. The allowance covers charged work only and
/// does not undo mutations or side effects of the closure. It follows the
/// same threads as [`Request::run`] and no thread the closure starts itself.
///
/// ```
/// use icosa::{Set, runtime::with_budget};
/// let a: Set = "{ A[i] : 0 <= i < 10 }".parse()?;
/// let b: Set = "{ A[i] : i >= 0 }".parse()?;
/// if let Some(subset) = with_budget(128, || a.is_subset(&b))? {
///     assert!(subset);
/// }
/// # Ok::<(), icosa::Error>(())
/// ```
pub fn with_budget<T>(budget: usize, operation: impl FnOnce() -> Result<T>) -> Result<Option<T>> {
    let mut request = current().unwrap_or_default();
    request.check()?;
    let end = request.total().saturating_add(budget);
    if request.restriction().0.is_some_and(|limit| limit <= end) {
        let result = operation()?;
        check()?;
        return Ok(Some(result));
    }
    let local = Arc::new(Allowance { end, exhausted: AtomicBool::new(false) });
    request.local = Some(Arc::clone(&local));
    let result = scope(Some(request), operation);
    check()?;
    match result {
        Ok(_) | Err(Error::Limit(Limit::Work)) if local.exhausted.load(Relaxed) => Ok(None),
        other => other.map(Some),
    }
}

const DEFAULT_WORKSPACE_BYTES: usize = 128 * 1024 * 1024;

#[derive(Debug, Default)]
struct Usage {
    live: AtomicUsize,
    peak: AtomicUsize,
    /// The explicit limit, if `limited`.
    limit: AtomicUsize,
    limited: AtomicBool,
}

impl Usage {
    fn set_limit(&self, bytes: Option<usize>) {
        self.limit.store(bytes.unwrap_or_default(), Relaxed);
        self.limited.store(bytes.is_some(), Relaxed);
    }

    fn limit(&self) -> Option<usize> {
        self.limited.load(Relaxed).then(|| self.limit.load(Relaxed))
    }

    fn cap(&self) -> usize {
        self.limit().unwrap_or(DEFAULT_WORKSPACE_BYTES)
    }

    /// The live bytes after a reservation that fits within the limit.
    fn grown(live: usize, limit: usize, requested: usize) -> Result<usize> {
        let available = limit.saturating_sub(live);
        if requested > available {
            Err(Error::Limit(Limit::Workspace { requested, available }))
        } else {
            Ok(live + requested)
        }
    }

    fn reserve(&self, requested: usize) -> Result<()> {
        let limit = self.cap();
        let grow = |live| Self::grown(live, limit, requested).ok();
        // Success and failure both return the live bytes that decided them.
        let live = self.live.try_update(Relaxed, Relaxed, grow).unwrap_or_else(|live| live);
        self.peak.fetch_max(Self::grown(live, limit, requested)?, Relaxed);
        Ok(())
    }

    fn release(&self, bytes: usize) {
        self.live.fetch_sub(bytes, Relaxed);
    }
}

fn bytes(cells: usize) -> Result<usize> {
    cells.checked_mul(size_of::<Int>()).ok_or(Error::ALLOCATION)
}

/// Bytes that count toward the [workspace limit](Request::with_workspace_limit) of the active
/// request until this value is dropped. Without a request, the default limit applies to each
/// value alone.
///
/// ```
/// use icosa::{Request, runtime::Workspace};
/// let request = Request::default().with_workspace_limit(64);
/// let result = request.run(|| Workspace::new()?.include::<u64>(100));
/// assert!(result.is_err());
/// ```
#[derive(Debug, Default)]
pub struct Workspace {
    request: Option<Request>,
    bytes: usize,
}

impl Workspace {
    /// An empty account.
    pub fn new() -> Result<Self> {
        Self::for_model(0)
    }

    /// Reject a model that cannot fit even its initial table.
    pub(crate) fn for_model(min_cells: usize) -> Result<Self> {
        let request = current().unwrap_or_default();
        request.check()?;
        let usage = &request.state.workspace;
        Usage::grown(usage.live.load(Relaxed), usage.cap(), bytes(min_cells)?)?;
        Ok(Self { request: Some(request), bytes: 0 })
    }

    pub(crate) fn fork(&self) -> Self {
        Self { request: self.request.clone(), bytes: 0 }
    }

    pub(crate) fn tracked(&self) -> bool {
        self.request.is_some()
    }

    /// Reserve an array of `count` items. Fails with [`Limit::Workspace`] if it does not fit.
    pub fn include<T>(&mut self, count: usize) -> Result<()> {
        let extra = count.checked_mul(size_of::<T>()).ok_or(Error::ALLOCATION)?;
        let bytes = self.bytes.checked_add(extra).ok_or(Error::ALLOCATION)?;
        self.resize(bytes.div_ceil(size_of::<Int>()))
    }

    pub(crate) fn resize(&mut self, cells: usize) -> Result<()> {
        let Some(request) = &self.request else { return Ok(()) };
        let next = bytes(cells)?;
        let usage = &request.state.workspace;
        if next > self.bytes {
            request.check()?;
            usage.reserve(next - self.bytes)?;
        } else if next < self.bytes {
            usage.release(self.bytes - next);
        }
        self.bytes = next;
        Ok(())
    }
}

impl Drop for Workspace {
    fn drop(&mut self) {
        if let Some(request) = &self.request
            && self.bytes != 0
        {
            request.state.workspace.release(self.bytes);
        }
    }
}

/// A counter that nested loops share. It charges one unit of [`Work::Traversal`] for 32 visits
/// and carries the rest, so a short walk is free and a long walk checks the request.
#[derive(Debug, Default)]
pub struct Traversal(usize);

impl Traversal {
    #[inline]
    pub fn step(&mut self) -> Result<()> {
        self.add(1)
    }

    #[inline]
    pub fn add(&mut self, visits: usize) -> Result<()> {
        const BLOCK: usize = 32;
        // Split before adding so even a saturated product is representable.
        let pending = self.0 + visits % BLOCK;
        let units = visits / BLOCK + pending / BLOCK;
        self.0 = pending % BLOCK;
        if units == 0 { Ok(()) } else { charge(Work::Traversal, units) }
    }
}

/// A local allowance of comparisons. Each unit spent also counts as a visit of
/// the request, so a long walk stops at a deadline.
pub(crate) struct Meter<'a> {
    left: &'a mut usize,
    visits: Traversal,
}

impl<'a> Meter<'a> {
    /// Spend from `left`, which holds the units that remain for a later operation.
    pub(crate) fn new(left: &'a mut usize) -> Self {
        Self { left, visits: Traversal::default() }
    }

    /// Whether `units` remain.
    pub(crate) fn covers(&self, units: usize) -> bool {
        units <= *self.left
    }

    /// Spend `units` and charge the request. `false`: fewer remain, and none are spent.
    pub(crate) fn take(&mut self, units: usize) -> Result<bool> {
        let Some(rest) = self.left.checked_sub(units) else { return Ok(false) };
        *self.left = rest;
        self.visits.add(units)?;
        Ok(true)
    }
}

pub(crate) fn expansion(tests: usize) -> Result<()> {
    if tests < 32 {
        return Ok(());
    }
    charge(Work::Expansion, tests / 32)
}

fn current() -> Option<Request> {
    ACTIVE.with_borrow(Clone::clone)
}

pub(crate) fn active() -> bool {
    ACTIVE.with_borrow(Option::is_some)
}

// A waiting Rayon worker can execute an unrelated job, even one with no
// request. Always install the caller's scope and restore on unwind.
fn scope<T>(request: Option<Request>, operation: impl FnOnce() -> T) -> T {
    struct Restore(Option<Request>);
    impl Drop for Restore {
        fn drop(&mut self) {
            ACTIVE.set(self.0.take());
        }
    }
    let _restore = Restore(ACTIVE.replace(request));
    operation()
}

/// A reusable, private pool for operations in a closure. Values and schedules
/// can be used outside the context, including in another pool.
///
/// ```
/// use icosa::{Set, runtime::Context};
/// let ctx = Context::new(1)?;
/// let points: Set = "{ A[i] : 0 <= i < 10 }".parse()?;
/// let simplified = ctx.run(|| points.simplify())?;
/// assert!(points.is_equal(&simplified)?);
/// # Ok::<(), icosa::Error>(())
/// ```
#[derive(Debug)]
#[non_exhaustive]
pub struct Context {
    #[cfg(feature = "parallel")]
    pool: rayon::ThreadPool,
}

/// The usual stack of a main thread. A search must not depend on where it runs.
#[cfg(feature = "parallel")]
const STACK: usize = 8 << 20;

impl Context {
    /// Reserve exactly `workers` threads, each with a stack of 8 MiB. One selects serial
    /// execution.
    pub fn new(workers: usize) -> Result<Self> {
        if workers == 0 {
            return Err(invalid("worker count must be positive"));
        }
        #[cfg(feature = "parallel")]
        {
            if workers > rayon::max_num_threads() {
                return Err(invalid("worker count exceeds the thread pool limit"));
            }
            let pool = rayon::ThreadPoolBuilder::new()
                .num_threads(workers)
                .stack_size(STACK)
                .build()
                .map_err(|e| invalid(format!("could not create worker pool: {e}")))?;
            Ok(Self { pool })
        }
        #[cfg(not(feature = "parallel"))]
        if workers == 1 {
            Ok(Self {})
        } else {
            Err(Error::Unsupported("this build only supports one worker"))
        }
    }

    pub fn workers(&self) -> usize {
        #[cfg(feature = "parallel")]
        {
            self.pool.current_num_threads()
        }
        #[cfg(not(feature = "parallel"))]
        {
            1
        }
    }

    /// Run a synchronous operation with this pool's worker limit. A request
    /// or local allowance active on the calling thread stays active inside.
    pub fn run<T: Send>(&self, operation: impl FnOnce() -> T + Send) -> T {
        #[cfg(feature = "parallel")]
        {
            let active = current();
            self.pool.install(|| scope(active, operation))
        }
        #[cfg(not(feature = "parallel"))]
        {
            operation()
        }
    }
}

#[cfg(feature = "parallel")]
fn large(n: usize) -> bool {
    n >= 128 && rayon::current_num_threads() > 1
}

/// The result of every item, or the error of the first item that fails.
///
/// Under a request every item runs, also after a failure, and a stopped request decides the
/// error. So neither the error nor the charge depends on the workers.
pub(crate) fn map<T: Send, U: Send>(
    items: impl ExactSizeIterator<Item = T>,
    f: impl Fn(T) -> Result<U> + Sync,
) -> Result<Vec<U>> {
    #[cfg(feature = "parallel")]
    if large(items.len()) {
        let jobs: Vec<_> = items.collect();
        let active = current();
        let run = |x| scope(active.clone(), || f(x));
        let results: Vec<_> = jobs.into_par_iter().map(run).collect();
        check()?;
        return results.into_iter().collect();
    }
    if !active() {
        return items.map(f).collect();
    }
    let results: Vec<_> = items.map(f).collect();
    check()?;
    results.into_iter().collect()
}

pub(crate) fn first<T: Send, U: Send>(
    mut items: impl ExactSizeIterator<Item = T>,
    f: impl Fn(T) -> crate::Result<Option<U>> + Sync,
) -> crate::Result<Option<U>> {
    // Charge only the inspected prefix. Speculative probes could spend
    // a finite allowance beyond an already conclusive answer.
    let request = current();
    let counted = |r: &Request| r.local.is_some() || !r.state.uncounted;
    if request.as_ref().is_some_and(counted) {
        let mut visits = Traversal::default();
        for item in items {
            visits.step()?;
            if let Some(answer) = f(item)? {
                return Ok(Some(answer));
            }
        }
        return Ok(None);
    }
    // A failure at the first key needs neither a job vector nor a pool.
    if let Some(item) = items.next()
        && let Some(answer) = f(item)?
    {
        return Ok(Some(answer));
    }
    let probe = |x| f(x).transpose();
    #[cfg(feature = "parallel")]
    if large(items.len()) {
        return items
            .collect::<Vec<_>>()
            .into_par_iter()
            .find_map_first(|x| scope(request.clone(), || probe(x)))
            .transpose();
    }
    items.find_map(probe).transpose()
}

/// What stopped an operation before it could decide the result. A request shares its work
/// allowance across all solver retries.
///
/// [`Work`](Self::Work) is a resource of the whole request. No operation absorbs it. A closed
/// count or sum can answer [`Workspace`](Self::Workspace) or [`Allocation`](Self::Allocation)
/// with another method, and reports it only if no method finishes. Every fusion mode but
/// [`Fusion::Joint`](crate::schedule::Fusion::Joint) can answer a workspace limit with
/// components. An operation can absorb a cap that it expects and try another proof, so a cap
/// reaches the caller only when no alternative remains.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, thiserror::Error)]
#[non_exhaustive]
pub enum Limit {
    #[error("request work")]
    Work,
    /// Additional dense solver storage would exceed the available bytes.
    #[error("solver workspace (requested {requested} bytes, {available} available)")]
    Workspace { requested: usize, available: usize },
    #[error("solver allocation")]
    Allocation,
    /// A limit that the caller passed as an argument.
    #[error("{0}")]
    Argument(&'static str),
    /// A fixed cap of one algorithm.
    #[error("{0}")]
    Cap(FixedCap),
}

impl Limit {
    pub(crate) const fn cap(cap: Cap) -> Self {
        Self::Cap(FixedCap(cap))
    }
}

/// Names a cap for people. The set of caps changes with the algorithms.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, thiserror::Error)]
#[error("{0}")]
pub struct FixedCap(pub(crate) Cap);

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, thiserror::Error)]
pub(crate) enum Cap {
    #[error("constant size")]
    ConstantSize,
    #[error("scan range")]
    ScanRange,
    #[error("Presburger expansion")]
    PresburgerExpansion,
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
    #[error("schedule coefficient width")]
    ScheduleCoefficientWidth,
    #[error("calls and cells of one loop program: copy or separate fewer loops")]
    LoopCopies,
    #[error("alternatives in the condition of a mark")]
    MarkTests,
    #[error("generated i128 constant")]
    GeneratedI128Constant,
}
