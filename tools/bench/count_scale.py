"""Measure symbolic counts and fixed queries."""

import argparse
import json
import multiprocessing
import signal
from heapq import heappop, heappush
from statistics import median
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


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--runs", type=int, default=3)
    parser.add_argument("--timeout-ms", type=int, default=5000)
    parser.add_argument("--families", nargs="+", help="select case families, e.g. image4 image5")
    parser.add_argument("--barvinok", action="store_true", help="time Barvinok builds in an isolated process per case")
    args = parser.parse_args(argv)
    if min(args.runs, args.timeout_ms) < 1:
        parser.error("runs and timeout must be positive")
    run = barvinok if args.barvinok else benchmark
    for case in cases():
        if args.families is None or case[0] in args.families:
            run(args, *case)


if __name__ == "__main__":
    raise SystemExit(main())
