//! Count the allocations and the solver work of one prepared operation in the instrumented worker.
#[cfg(icosa_allocations)]
#[global_allocator]
static ALLOCATOR: &stats_alloc::StatsAlloc<std::alloc::System> = &stats_alloc::INSTRUMENTED_SYSTEM;

#[cfg(icosa_allocations)]
pub(super) fn record<T>(op: impl FnOnce() -> icosa::Result<T>) -> icosa::Result<T> {
    use icosa::{Request, runtime::Work};
    let request = Request::default();
    let region = stats_alloc::Region::new(ALLOCATOR);
    let result = request.run(op);
    let delta = region.change();
    eprintln!(
        "allocations={} bytes_allocated={} pivots={} cuts={}",
        delta.allocations,
        delta.bytes_allocated,
        request.count(Work::Pivot),
        request.count(Work::Cut)
    );
    result
}

#[cfg(not(icosa_allocations))]
pub(super) fn record<T>(op: impl FnOnce() -> icosa::Result<T>) -> icosa::Result<T> {
    op()
}

pub(super) fn peak() {
    if let Ok(status) = std::fs::read_to_string("/proc/self/status")
        && let Some(line) = status.lines().find(|l| l.starts_with("VmHWM:"))
    {
        eprintln!("peak_kib={}", line.split_whitespace().nth(1).unwrap());
    }
}
