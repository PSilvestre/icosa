//! Run engine work without the interpreter lock, under requests that signals can stop.
use crate::errors::{error, failure};
use engine as rs;
use pyo3::{exceptions::PyValueError, prelude::*};
use rs::schedule::explain::Explanation;
use std::cell::Cell;
use std::collections::BTreeMap;
use std::sync::mpsc::{RecvTimeoutError, channel};
use std::sync::{Arc, OnceLock};
use std::thread;
use std::time::Duration;

thread_local! {
    /// Whether this thread runs the operation of a `Request`.
    static INSIDE: Cell<bool> = const { Cell::new(false) };
}

/// The time between two checks for signals.
const POLL: Duration = Duration::from_millis(50);

/// Work units that usually take less time than the start of a helper thread.
const SHORT: usize = 256;

/// The usual stack of a main thread, which is also that of a worker pool.
const STACK: usize = 8 << 20;

/// Release the interpreter lock during `operation` and raise its failure in Python.
/// The operation charges the request that is active on this thread.
pub(crate) fn detached<T: Send>(
    py: Python<'_>,
    operation: impl FnOnce() -> rs::Result<T> + Send,
) -> PyResult<T> {
    py.detach(operation).map_err(error)
}

/// Like `detached`, for work that can take long. It has a request on every thread, so its
/// limits do not depend on the thread. A signal can stop it on the main thread, where short
/// work finishes on this thread and longer work starts again on a helper thread.
pub(crate) fn searching<T: Send>(
    py: Python<'_>,
    operation: impl Fn() -> rs::Result<T> + Send + Sync,
) -> PyResult<T> {
    if INSIDE.get() {
        return detached(py, operation);
    }
    let request = rs::Request::uncounted();
    if !receives_signals(py)? {
        return detached(py, || request.run(operation));
    }
    if let Some(value) = detached(py, || rs::runtime::with_budget(SHORT, &operation))? {
        return Ok(value);
    }
    polled(py, &request, || request.run(operation))?.map_err(error)
}

/// Release the interpreter lock during `operation`, which starts `request` itself.
/// A signal cancels the request.
pub(crate) fn interruptible<T: Send>(
    py: Python<'_>,
    request: &rs::Request,
    operation: impl FnOnce() -> T + Send,
) -> PyResult<T> {
    if receives_signals(py)? { polled(py, request, operation) } else { Ok(py.detach(operation)) }
}

/// Python handles signals only on its main thread. An operation inside a request must stay on
/// the thread of that request.
fn receives_signals(py: Python<'_>) -> PyResult<bool> {
    if cfg!(target_arch = "wasm32") || INSIDE.get() {
        return Ok(false);
    }
    let threading = py.import("threading")?;
    let main = threading.call_method0("main_thread")?.getattr("ident")?;
    main.eq(threading.call_method0("get_ident")?)
}

/// Run `operation` on a helper thread while this thread handles signals.
fn polled<T: Send>(
    py: Python<'_>,
    request: &rs::Request,
    operation: impl FnOnce() -> T + Send,
) -> PyResult<T> {
    py.detach(|| {
        thread::scope(|scope| {
            let (done, finished) = channel::<()>();
            let work = move || {
                // Dropping the sender wakes the receiver, also after a panic.
                let _done = done;
                operation()
            };
            let worker = thread::Builder::new().stack_size(STACK).spawn_scoped(scope, work)?;
            let mut raised = None;
            while finished.recv_timeout(POLL) == Err(RecvTimeoutError::Timeout) {
                // Take every signal here, not in the caller's cleanup. The last one decides.
                if let Err(signal) = Python::attach(|py| py.check_signals()) {
                    request.cancel();
                    raised = Some(signal);
                }
            }
            let value = worker.join().unwrap_or_else(|panic| std::panic::resume_unwind(panic));
            raised.map_or(Ok(value), Err)
        })
    })
}

/// Marks this thread as inside a request until it is dropped. A waiting pool thread can run
/// another request, so the earlier mark comes back.
struct Inside(bool);

impl Inside {
    fn enter() -> Self {
        Self(INSIDE.replace(true))
    }
}

impl Drop for Inside {
    fn drop(&mut self) {
        INSIDE.set(self.0);
    }
}

/// Limits, cancellation, counters and an optional worker pool for one operation.
#[pyclass(frozen, module = "icosa")]
pub(crate) struct Request {
    inner: rs::Request,
    context: Option<Py<Context>>,
    report: Option<Box<OnceLock<Arc<Explanation>>>>,
}

impl Request {
    pub(crate) fn over(inner: rs::Request, explain: bool, context: Option<Py<Context>>) -> Self {
        Self { inner, context, report: explain.then(Box::default) }
    }

    /// Run one search and return its evidence, with its result.
    pub(crate) fn explained<T: Send>(
        &self,
        py: Python<'_>,
        search: impl FnOnce() -> rs::Result<T> + Send,
    ) -> PyResult<(rs::Result<T>, Arc<Explanation>)> {
        let run = || Explanation::run(&self.inner, search);
        let (result, report) = interruptible(py, &self.inner, || match &self.context {
            Some(context) => context.get().0.run(run),
            None => run(),
        })?;
        let report = Arc::new(report);
        if let Some(slot) = &self.report {
            let _ = slot.set(report.clone());
        }
        Ok((result, report))
    }
}

#[pymethods]
impl Request {
    #[new]
    #[pyo3(signature=(*, limit=None, timeout_ms=None, workspace_limit=None, explain=false, context=None))]
    fn new(
        limit: Option<usize>,
        timeout_ms: Option<u64>,
        workspace_limit: Option<usize>,
        explain: bool,
        context: Option<Py<Context>>,
    ) -> Self {
        let timeout = timeout_ms.map(Duration::from_millis);
        let inner = rs::Request::new(limit, timeout).with_workspace_limit(workspace_limit);
        Self::over(inner, explain, context)
    }

    fn __repr__(&self) -> String {
        format!("Request(total={})", self.inner.total())
    }

    /// Evidence of the last search in the operation, including failed attempts.
    #[getter]
    fn explanation<'py>(&self, py: Python<'py>) -> PyResult<Option<Bound<'py, PyAny>>> {
        let report = self.report.as_ref().and_then(|slot| slot.get());
        report.map(|report| evidence(py, report)).transpose()
    }

    /// Call `operation()` once and return its result.
    ///
    /// Every algebra and scheduling call inside shares this request, including
    /// operators. With a context the operation runs on a thread of its pool, and
    /// a signal such as Ctrl-C cancels the request. The operation then stops at its
    /// next call into Icosa. Without a context it runs on this thread, where a
    /// signal waits for the end of the current call. `rank`,
    /// `Case.solve` and `Problem.explain` start their own requests, so call them
    /// outside.
    /// An exception raised by the operation propagates unchanged. A normal
    /// return after cancellation, the deadline or an exhausted limit raises
    /// the request's error. Threads started by the operation and deferred
    /// work such as generators run outside the request.
    fn run(&self, py: Python<'_>, operation: Py<PyAny>) -> PyResult<Option<Py<PyAny>>> {
        let mut returned = None;
        let enter = || {
            let call = || {
                let _inside = Inside::enter();
                returned = Some(Python::attach(|py| operation.call0(py)));
                Ok(())
            };
            let Some(slot) = &self.report else { return self.inner.run(call) };
            let (finished, mut report) = Explanation::run(&self.inner, call);
            // An exception passes through the engine as a value.
            if let Some(Err(exception)) = &returned
                && let Some((name, detail)) = failure(exception)
            {
                report.outcome = name;
                report.detail = Some(detail);
            }
            if report.solver.is_some() {
                let _ = slot.set(Arc::new(report));
            }
            finished
        };
        let finished = match &self.context {
            Some(context) => interruptible(py, &self.inner, || context.get().0.run(enter))?,
            None => py.detach(enter),
        };
        let value = returned.transpose()?;
        finished.map_err(error)?;
        Ok(value)
    }

    /// Stop the operation at its next check. Any thread can call this.
    fn cancel(&self) {
        self.inner.cancel();
    }

    /// The byte allowance of the dense solver workspace, or None for the default.
    #[getter]
    fn workspace_limit(&self) -> Option<usize> {
        self.inner.workspace_limit()
    }

    /// The most workspace bytes in use at one time.
    #[getter]
    fn peak_workspace_bytes(&self) -> usize {
        self.inner.peak_workspace_bytes()
    }

    /// Work units by kind, and their total.
    #[getter]
    fn stats(&self) -> BTreeMap<&'static str, usize> {
        let mut stats = BTreeMap::from([("total", self.inner.total())]);
        stats.extend(self.inner.counts());
        stats
    }
}

/// Search evidence as Python dictionaries and lists.
pub(crate) fn evidence<'py>(py: Python<'py>, report: &Explanation) -> PyResult<Bound<'py, PyAny>> {
    let json = serde_json::to_string(report).map_err(|e| PyValueError::new_err(e.to_string()))?;
    py.import("json")?.call_method1("loads", (json,))
}

/// A reusable worker pool. Pass it to a `Request`.
#[pyclass(frozen, module = "icosa")]
pub(crate) struct Context(rs::runtime::Context);

#[pymethods]
impl Context {
    #[new]
    fn new(py: Python<'_>, workers: usize) -> PyResult<Self> {
        detached(py, || rs::runtime::Context::new(workers)).map(Self)
    }

    fn __repr__(&self) -> String {
        format!("Context(workers={})", self.workers())
    }

    /// The number of worker threads.
    #[getter]
    fn workers(&self) -> usize {
        self.0.workers()
    }
}
