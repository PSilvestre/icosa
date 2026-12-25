//! Count one prepared operation only in the instrumented worker.
#[cfg(feature = "allocation-metrics")]
#[global_allocator]
static ALLOCATOR: &stats_alloc::StatsAlloc<std::alloc::System> = &stats_alloc::INSTRUMENTED_SYSTEM;

pub(super) fn record<T>(op: impl FnOnce() -> T) -> T {
    #[cfg(feature = "allocation-metrics")]
    let region = stats_alloc::Region::new(ALLOCATOR);
    let result = op();
    #[cfg(feature = "allocation-metrics")]
    {
        let delta = region.change();
        eprintln!("allocations={} bytes_allocated={}", delta.allocations, delta.bytes_allocated);
    }
    result
}

pub(super) fn peak() {
    if let Ok(status) = std::fs::read_to_string("/proc/self/status")
        && let Some(line) = status.lines().find(|l| l.starts_with("VmHWM:"))
    {
        eprintln!("peak_kib={}", line.split_whitespace().nth(1).unwrap());
    }
}
