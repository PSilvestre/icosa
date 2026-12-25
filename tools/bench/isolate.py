"""Run one measurement in a child process with limits on its time and memory."""

import json
import os
import signal
import subprocess
from select import select
from tempfile import TemporaryFile
from time import perf_counter_ns


def limits(memory_mib):
    """Cap the address space of a child process and disable its core dumps."""
    import resource

    def apply():
        resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
        cap = memory_mib * 1024**2
        resource.setrlimit(resource.RLIMIT_AS, (cap, cap))

    return apply


def isolated(command, timeout_ms, memory_mib):
    """Collect Linux per-child CPU and peak RSS even for a killed trial."""
    preexec = limits(memory_mib)
    # File-backed capture avoids filling a pipe before wait4 reaps the worker.
    with TemporaryFile() as out, TemporaryFile() as err:
        start = perf_counter_ns()
        with subprocess.Popen(command, stdout=out, stderr=err, preexec_fn=preexec) as worker:
            fd = os.pidfd_open(worker.pid)
            try:
                ready, _, _ = select([fd], [], [], timeout_ms / 1000)
                if not ready:
                    os.kill(worker.pid, signal.SIGKILL)
                _, status, usage = os.wait4(worker.pid, 0)
                worker.returncode = os.waitstatus_to_exitcode(status)
            finally:
                os.close(fd)
        timing = dict(
            exit=worker.returncode,
            wall_ns=perf_counter_ns() - start,
            cpu_ns=round((usage.ru_utime + usage.ru_stime) * 1e9),
            peak_rss_bytes=usage.ru_maxrss * 1024,
        )
        out.seek(0)
        err.seek(0)
        stdout = out.read().decode(errors="replace").strip()
        stderr = err.read(4096).decode(errors="replace").strip()
    if stderr:
        timing["stderr"] = stderr
    if not ready:
        return dict(timing, error="process timeout", limit="timeout", stdout=stdout)
    try:
        result = json.loads(stdout)
    except json.JSONDecodeError:
        return dict(timing, error="invalid worker output", limit=None, stdout=stdout)
    if not isinstance(result, dict):
        return dict(timing, error="expected a JSON object", limit=None, stdout=stdout)
    result.setdefault("limit", None)
    return result | timing
