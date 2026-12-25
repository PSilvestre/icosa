"""Measure symbolic counts and fixed queries, or run isolated projection trials."""

import argparse
import json
import multiprocessing
import os
import random
import signal
import subprocess
import sys
from contextlib import nullcontext
from heapq import heappop, heappush
from pathlib import Path
from select import select
from statistics import median
from tempfile import TemporaryFile
from time import perf_counter_ns, thread_time_ns


def projected(weights, n):
    """Shortest path to each residue, then add copies of the first generator."""
    step = weights[0]
    starts = {0: 0}
    queue = [(0, 0)]
    while queue:
        value, residue = heappop(queue)
        if value != starts[residue]:
            continue
        for weight in weights[1:]:
            candidate = value + weight
            key = candidate % step
            if key not in starts or candidate < starts[key]:
                starts[key] = candidate
                heappush(queue, (candidate, key))
    return sum(max(0, 1 + (n - start) // step) for start in starts.values())


def cases():
    n = 10**12
    cube = "0<=i<N and 0<=j<N and 0<=k<N"
    for d in (17, 83, 84, 85, 86, 1009, 1000003):
        cycle = f"(i+j)%{d}=0 and (j+k)%{d}=0 and (k+i)%{d}=0"
        # All three coordinates agree modulo d, and twice their residue is zero.
        residues = [0] if d % 2 else [0, d // 2]
        count = sum(((n + d - 1 - r) // d) ** 3 for r in residues)
        yield "cycle", d, f"[N]->{{T[i,j,k]:{cube} and {cycle}}}", n, count, None

    for d in (17, 101, 1009, 1000003):
        size = 100 * d * (d + 2)
        chain = f"(i+j)%{d}=0 and (j+k)%{d + 2}=0"
        count = size**3 // (d * (d + 2))
        yield "chain", d, f"[N]->{{T[i,j,k]:{cube} and {chain}}}", size, count, None

    for d in (5, 17, 37, 1009):
        for k in (2, 3, 4, 5):
            weights = (d, d + 4, d + 10, d + 12, d + 15)[:k]
            axes = "xyzuv"[:k]
            guard = " and ".join(f"{x}>=0" for x in axes)
            total = "+".join(f"{w}*{x}" for x, w in zip(axes, weights))
            image = f"exists({','.join(axes)}:{guard} and i={total})"
            text = f"[N]->{{T[i]:0<=i<=N and {image}}}"
            yield f"image{k}", d, text, n, projected(weights, n), None

    for k in (4, 8, 12, 16, 32, 64, 128, 256, 512, 1024):
        count = n**2 + (k - 1) * (2 * n - 1)
        for label, limit, axis in [
            ("overlap", 1024, lambda i: "y"),
            ("floor-overlap", 64, lambda i: "y-2*floor(x/3)"),
            ("floor-shift", 12, lambda i: f"y-2*floor((x+{3*i})/3)+{2*i}"),
            ("floor-linear", 12, lambda i: f"y-2*floor(({3*i+1}*x)/3)+{2*i}*x"),
            ("floor-reverse", 12, lambda i: "y+2*floor((2-x)/3)" if i % 2 else "y-2*floor(x/3)"),
        ]:
            if k <= limit:
                boxes = ";".join(
                    f"T[x,y]:{i}<=x<N+{i} and {i}<={axis(i)}<N+{i}" for i in range(k)
                )
                yield label, k, "[N]->{" + boxes + "}", n, count, None

    limit = 10**9
    for d in (7, 17, 101, 1009, 1000003):
        text = f"[N]->{{T[x,y]:0<=x<N and 0<=y and {d}*y<{limit}-N}}"
        # For q rows, the largest feasible N is limit + d - 1 - d*q.
        top = limit + d - 1
        q = top // (2 * d)
        peak = max(rows * (top - d * rows) for rows in (q, q + 1))
        size = limit // 3
        yield "peak", d, text, size, size * ((top - size) // d), peak


def measure(args, case, phase, call, expected, evaluate=lambda x: x):
    import icosa

    wall, cpu = [], []
    row = dict(case, phase=phase)
    for i in range(args.runs + 1):
        request = icosa.Request(timeout_ms=args.timeout_ms)
        start = perf_counter_ns()
        before = thread_time_ns()
        try:
            result = request.run(call)
        except (icosa.BudgetExceeded, icosa.Deadline) as exc:
            row.update(error=str(exc), trial=i, work=request.stats)
            print(json.dumps(row), flush=True)
            return None
        cpu.append(thread_time_ns() - before)
        wall.append(perf_counter_ns() - start)
        actual = evaluate(result)
        if actual != expected:
            raise ValueError(row, actual, expected)
        if i != args.runs:
            del result
    row.update(wall_us=median(wall[1:]) / 1000, cpu_us=median(cpu[1:]) / 1000)
    if phase == "build":
        pieces = result.pieces()
        row.update(pieces=len(pieces), terms=sum(len(p) for _, p in pieces))
    row.update(answer=expected, work=request.stats)
    print(json.dumps(row), flush=True)
    return result


def benchmark(args, family, scale, text, n, count, peak):
    import icosa

    case = {"family": family, "scale": scale, "domain": text, "N": n}
    domain = icosa.Set(text)
    formula = measure(args, case, "build", domain.cardinality, count, lambda p: p(N=n))
    measure(args, case, "fixed", lambda: domain.count(N=n), count)
    if formula is not None:
        measure(args, case, "evaluate", lambda: formula(N=n), count)
        if peak is not None:
            measure(args, case, "maximum", formula.maximum, peak)


def reference(case, count, runs, timeout):
    """Time symbolic builds like `measure`. SIGALRM ends the process if one is too slow."""
    import islpy as isl

    domain = isl.Set(case["domain"])
    build, simplify = [], []
    for _ in range(runs + 1):
        signal.setitimer(signal.ITIMER_REAL, timeout)
        start = thread_time_ns()
        expression = domain.card()
        counted = thread_time_ns()
        simple = expression.coalesce()
        build.append(counted - start)
        simplify.append(thread_time_ns() - counted)
    signal.setitimer(signal.ITIMER_REAL, 0)
    point = isl.Point.zero(expression.get_domain_space())
    point = point.set_coordinate_val(isl.dim_type.param, 0, case["N"])
    for actual in (expression.eval(point).to_python(), simple.eval(point).to_python()):
        if actual != count:
            raise ValueError(case, actual, count)
    row = dict(case, answer=count, cpu_us=median(build[1:]) / 1000)
    row.update(coalesce_us=median(simplify[1:]) / 1000, first_us=build[0] / 1000)
    print(json.dumps(row), flush=True)


def barvinok(args, family, scale, text, n, count, _peak):
    # The native call has no Icosa request deadline. Isolate each case so
    # a timeout cannot interrupt another measurement or hide a mismatch.
    case = dict(family=family, scale=scale, domain=text, N=n, phase="barvinok")
    job = (case, count, args.runs, args.timeout_ms / 1000)
    worker = multiprocessing.get_context("spawn").Process(target=reference, args=job)
    worker.start()
    worker.join()
    if worker.exitcode == -signal.SIGALRM:
        print(json.dumps(dict(case, error="build timeout")), flush=True)
    elif worker.exitcode:
        raise RuntimeError(case, worker.exitcode)


def projection_cases(suite):
    """Keep the geometry traversal independent of the product replays."""
    quick = suite == "quick"
    for name in ("chambers", "guards"):
        for size in ((2,) if quick else (4, 8, 16, 32)):
            yield name, size, "geometry", size
    for size in ((4,) if quick else (8, 14)):
        yield "width", size, "geometry", None
        yield "thin", size, "geometry", 1
    for size in ((4,) if quick else (8, 16, 24)):
        for mode in ("default", "reference"):
            yield "strips", size, mode, 3
            yield "infeasible", size, mode, 0
    for size in ((3,) if quick else (10, 20, 40)):
        yield "dyadic", size, "reference", 2 * size - 1
    if quick:
        yield "cancel", 180, "reference", "cancelled"
        for name, count in (("line", 2), ("square", 3), ("shear", 3)):
            for mode in ("default", "reference"):
                yield name, 1, mode, count
        for size in (2, 9):
            for mode in ("early", "full"):
                yield f"gap{size}", size, mode, 1
    for size in ((1,) if quick else (2, 4, 8, 16)):
        axis = range(size + 1)
        sums = {2 * x + 3 * y + 5 * z for x in axis for y in axis for z in axis}
        for mode in ("default", "reference", "early", "full"):
            yield "cube", size, mode, len(sums)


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


def projection_trials(args, parser):
    if sys.platform != "linux" or not hasattr(os, "pidfd_open"):
        parser.error("isolated projection trials require Linux with pidfd support")
    cases = [
        case for case in projection_cases(args.suite)
        if (not args.families or case[0] in args.families)
        and (not args.modes or case[2] in args.modes)
    ]
    if not cases:
        parser.error("no matching projection cases")
    revision = args.revision or subprocess.check_output(
        ["git", "rev-parse", "HEAD"], cwd=Path(__file__).parent, text=True
    ).strip()
    binary = args.projection.resolve(strict=True)
    if args.output:
        args.output.parent.mkdir(exist_ok=True, parents=True)
    rng = random.Random(args.seed)
    ok = True
    with (args.output.open("w") if args.output else nullcontext(sys.stdout)) as output:
        for trial in range(1, args.runs + 1):
            rng.shuffle(cases)
            cases.sort(key=lambda case: case[2] != "geometry")
            for name, size, mode, expected in cases:
                command = [binary, name, str(size), str(args.budget), mode]
                result = isolated(command, args.timeout_ms, args.memory_mib)
                identity = dict(case=name, size=size, mode=mode)
                if result["exit"] or result.get("error") or result.get("limit") is not None:
                    ok = False
                elif any(result.get(key) != value for key, value in identity.items()):
                    result["error"] = "worker returned a different case"
                    ok = False
                elif not {"answer", "stats", "elapsed_ns"} <= result.keys():
                    result["error"] = "incomplete worker result"
                    ok = False
                elif expected is not None and result["answer"] != str(expected):
                    result.update(error="answer mismatch", expected=str(expected))
                    ok = False
                result.update(
                    identity, revision=revision, binary=str(binary),
                    suite=args.suite, trial=trial, seed=args.seed, budget=args.budget,
                    memory_mib=args.memory_mib, timeout_ms=args.timeout_ms,
                )
                print(json.dumps(result), file=output, flush=True)
    return 0 if ok else 1


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--runs", type=int, default=3)
    parser.add_argument("--timeout-ms", type=int, default=5000)
    parser.add_argument("--families", nargs="+", help="select case families, e.g. image4 image5")
    parser.add_argument("--barvinok", action="store_true", help="time Barvinok builds in an isolated process per case")
    trials = parser.add_argument_group("isolated Rust projection trials")
    trials.add_argument("--projection", type=Path, help="path to the projection_trial executable")
    trials.add_argument("--suite", choices=["quick", "stress"], default="quick")
    trials.add_argument("--modes", nargs="+", choices=["reference", "geometry", "early", "full", "default"])
    trials.add_argument("--budget", type=int, default=65_536)
    trials.add_argument("--memory-mib", type=int, default=1024)
    trials.add_argument("--seed", type=int, default=4321, help="trial ordering seed")
    trials.add_argument("--revision", help="worker revision (defaults to repository HEAD)")
    trials.add_argument("--output", type=Path, help="write projection JSONL here instead of stdout")
    args = parser.parse_args(argv)
    if min(args.runs, args.timeout_ms) < 1:
        parser.error("runs and timeout must be positive")
    if args.projection:
        if args.barvinok or min(args.budget, args.memory_mib) < 1:
            parser.error("projection requires positive limits and excludes --barvinok")
        return projection_trials(args, parser)
    if args.output or args.modes or args.revision or args.suite != "quick":
        parser.error("projection options require --projection")
    run = barvinok if args.barvinok else benchmark
    for case in cases():
        if args.families is None or case[0] in args.families:
            run(args, *case)


if __name__ == "__main__":
    raise SystemExit(main())
