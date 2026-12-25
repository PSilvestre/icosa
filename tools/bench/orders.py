"""Compare scheduling decisions with a common ISL loop generator and callback."""

import json
import statistics
import subprocess
import tempfile
from pathlib import Path
from time import perf_counter_ns

import icosa as ic
import islpy as isl
from lifetimes import locality
from scans import compile_cpp

CASES = {
    "pipeline": "",
    "lookahead": "; A[j] -> B[i] : j=i+3",
    "recurrence": "; B[i] -> A[i+1]",
    "barrier": "; A[i] -> B[j]",
}


def schedules(edges, rounds):
    domain = "[N] -> { A[i]: 0<=i<N; B[i]: 0<=i<N }"
    near = "[N] -> { A[i] -> B[i] }"
    hard = "[N] -> { A[i] -> B[i]" + edges + " }"
    d = isl.UnionSet(domain)
    valid = isl.UnionMap(hard).intersect_domain(d).intersect_range(d)
    reuse = isl.UnionMap(near).intersect_domain(d).intersect_range(d)
    sc = isl.ScheduleConstraints.on_domain(d).set_validity(valid).set_proximity(reuse)
    problem = ic.Problem(ic.Set(domain), ic.Relation(hard))
    solver = ic.Solver.pluto(goals=ic.Goals().near(ic.Relation(near)))
    solvers = {
        "icosa": lambda: problem.solve(solver).schedule_map,
        "isl": lambda: sc.compute_schedule().get_map().intersect_domain(d),
    }
    samples = {engine: [] for engine in solvers}
    clocks = {}
    for i in range(rounds + 1):
        for engine in reversed(solvers) if i % 2 else solvers:
            start = perf_counter_ns()
            clock = solvers[engine]()
            elapsed = perf_counter_ns() - start
            if i:
                samples[engine].append(elapsed)
            clocks[engine] = clock
    clocks["icosa"] = isl.UnionMap(str(clocks["icosa"]))
    for engine, times in clocks.items():
        yield engine, times, d, valid, statistics.median(samples[engine])


def independent_loop(times, domain, valid):
    if not times.domain().is_equal(domain) or not times.is_single_valued():
        raise ValueError("invalid timestamps")
    clock = isl.MultiUnionPwAff.from_union_map(times)
    if not valid.lex_ge_at_multi_union_pw_aff(clock).is_empty():
        raise ValueError("unordered dependence")
    # Find the first coordinate that separates iterations of A. Check all
    # dependences still tied on the enclosing prefix, including those on B.
    iterations = isl.UnionMap("[N] -> { A[i] -> A[j] : 0<=i<j<N }")
    for i in range(clock.dim(isl.dim_type.out)):
        axis = isl.MultiUnionPwAff.from_union_pw_aff(clock.get_union_pw_aff(i))
        tied = valid.eq_at_multi_union_pw_aff(axis)
        if not iterations.eq_at_multi_union_pw_aff(axis).is_equal(iterations):
            return tied.is_equal(valid)
        valid = tied
    raise ValueError("producer iterations never separated")


def trace(worker, n):
    events = subprocess.check_output([worker, str(n)], text=True).splitlines()
    seen = {}
    live = peak = 0
    for event in events:
        index = int(event[2:-1])
        if not 0 <= index < n or event in seen:
            raise ValueError(event)
        if event.startswith("A["):
            live += 1
        elif event.startswith("B[") and f"A[{index}]" in seen:
            live -= 1
        else:
            raise ValueError(event)
        seen[event] = len(seen)
        peak = max(peak, live)
    if live or len(seen) != 2 * n:
        raise ValueError("incomplete trace")
    steps = (seen[f"B[{i}]"] - seen[f"A[{i}]"] for i in range(n))
    return {"peak": peak, **locality(steps)}, events


def compare(name, edges, folder, n=16384, rounds=12):
    batch = 32
    results = {}
    workers = {}
    traces = {}
    for engine, times, domain, valid, solve_ns in schedules(edges, rounds):
        parallel = independent_loop(times, domain, valid)
        worker = compile_cpp(folder, times, engine)
        workers[engine] = worker
        metrics, traces[engine] = trace(worker, n)
        results[engine] = {
            "parallel": parallel,
            "solve_ns": solve_ns,
            **metrics,
            "samples_ns": [],
        }
    digests = {}
    for i in range(rounds + 1):
        for engine in reversed(workers) if i % 2 else workers:
            data = subprocess.check_output([workers[engine], str(n), str(batch)])
            elapsed, digest = map(int, data.split())
            if digest != digests.setdefault(engine, digest):
                raise ValueError("unstable trace")
            if i:
                results[engine]["samples_ns"].append(elapsed / batch)
    for result in results.values():
        result["median_ns"] = statistics.median(result["samples_ns"])
    same = traces["icosa"] == traces["isl"]
    if same and digests["icosa"] != digests["isl"]:
        raise ValueError("timed checksums disagree for equal traces")
    return {"case": name, "n": n, "same_trace": same, **results}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(dir="target") as tmp:
        for name, edges in CASES.items():
            print(json.dumps(compare(name, edges, Path(tmp))), flush=True)
