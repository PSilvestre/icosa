"""Compare equivalent inputs in isolated processes. Emit JSON lines and rank time lost."""

import argparse
import json
import os
import sys
from statistics import median
from time import perf_counter_ns

import icosa as ic

from count_scale import isolated
from ordering import chain


def union(parts):
    return "{" + "; ".join(parts) + "}"


def labels(size, variant):
    padded = variant in ("padded", "padded-reverse")
    names = [f"S{i:04}" if padded else f"S{i}" for i in range(size)]
    if variant in ("renamed", "padded-reverse"):
        names.reverse()
    if variant == "shuffled":
        return names[::2] + names[1::2]
    return names


def schedule(size, variant):
    names = labels(size, variant)
    problem = ic.Problem.parse(chain(names, reverse=variant == "reordered"))
    solver = ic.Solver.pluto(goals=ic.Goals().tie_break(names))

    def legal(result):
        problem.check(result)
        return result.schedule_map.is_injective()

    return lambda: problem.solve(solver), legal


def flow(size, variant):
    names = labels(size, variant)

    def relation(rows):
        return ic.Relation(union(reversed(rows) if variant == "reordered" else rows))

    split = size // 2
    writes = relation([f"{name}[] -> M[{i}]" for i, name in enumerate(names[:split])])
    reads = relation([f"{name}[] -> M[j]:0<=j<{split}" for name in names[split:]])
    clock = relation([f"{name}[] -> [{i}]" for i, name in enumerate(names)])
    domain = clock.domain()
    times = ic.Times(clock)
    accesses = ic.Accesses(reads=reads, must_writes=writes, exit=writes.range(), entry=reads.range())
    edges = writes.domain().product(reads.domain())

    def valid(result):
        empty = (result.war, result.waw, result.live_in, result.ambiguous)
        return result.raw == edges and result.live_out == writes and all(r.is_empty() for r in empty)

    return lambda: accesses.analyze(domain, times), valid


def difference(size, variant):
    whole = ic.Set(f"{{ P[i]: -1<=i<={size} }}")
    order = list(range(size))
    if variant == "lexical":
        order.sort(key=str)
    if variant in ("odd-first", "bounds-odd-first"):
        order.sort(key=lambda i: i % 2 == 0)
    if variant in ("bounds", "bounds-odd-first"):
        pieces = [f"P[i]: {i}<=i<={i}" for i in order]
    elif variant == "interval":
        pieces = [f"P[i]: 0<=i<{size}"]
    else:
        pieces = [f"P[{i}]" for i in order]
    removed = ic.Set(union(pieces))
    return lambda: whole - removed, lambda rest: rest.points() == [("P", [-1]), ("P", [size])]


def overlap(size, variant):
    axes = "y,x" if variant == "permuted" else "x,y"
    boxes = []
    for i in range(size):
        y = "y-2*floor(x/3)"
        if variant == "shifted":
            y = f"y-2*floor((x+{3*i})/3)+{2*i}"
        tests = [f"{i}<=x<N+{i}", f"{i}<={y}<N+{i}"]
        if variant == "redundant":
            tests.append("x>=-1")
        if variant == "constraints":
            tests.reverse()
        boxes.append(f"T[{axes}]: " + " and ".join(tests))
    if variant == "clauses":
        boxes.reverse()
    domain = ic.Set("[N]->" + union(boxes))

    def correct(poly):
        return poly(N=-1) == poly(N=0) == 0 and all(
            poly(N=n) == n*n + (size-1)*(2*n-1) for n in (1, 5, 10**6)
        )

    return domain.cardinality, correct


def projection(size, variant):
    axes = "z,x,y" if variant == "permuted" else "x,y,z"
    equation = "2*z=4*x+6*y" if variant == "scaled" else "z=2*x+3*y"
    tests = [f"0<=x<{size}", f"0<=y<{size}", equation]
    if variant == "constraints":
        tests.reverse()
    if variant == "redundant":
        tests += ["z>=0", f"z<{5*size}"]
    domain = ic.Set(f"{{ T[{axes}]: {' and '.join(tests)} }}")
    # Consecutive y values cover both parities. Reflect at the far corner.
    top = 5 * (size - 1)
    expected = set(range(top + 1)) - {1, top - 1}

    def project():
        return domain.project(2).project(1) if axes.startswith("z") else domain.project(0).project(0)

    return project, lambda result: {p for _, (p,) in result.points(limit=5*size)} == expected


NAMING = ("padded", "renamed", "shuffled", "reordered")
CASES = {
    "flow": (flow, (*NAMING, "padded-reverse")),
    "schedule": (schedule, NAMING),
    "difference": (difference, ("lexical", "odd-first", "bounds", "bounds-odd-first", "interval")),
    "overlap": (overlap, ("permuted", "shifted", "constraints", "clauses", "redundant")),
    "projection": (projection, ("permuted", "scaled", "constraints", "redundant")),
}


def trial(case, size, variant, runs):
    build, _ = CASES[case]
    call, valid = build(size, variant)
    samples = []
    for _ in range(runs + 1):
        request = ic.Request()
        start = perf_counter_ns()
        result = request.run(call)
        elapsed = perf_counter_ns() - start
        if not valid(result):
            return {"error": "wrong answer"}
        del result
        samples.append(elapsed)
    times = samples[1:]
    typical = median(times)
    return dict(
        ns=typical, mad_ns=median(abs(t - typical) for t in times), samples_ns=times,
        work=request.stats, workspace_bytes=request.peak_workspace_bytes,
    )


def spread(case, size, rows):
    ordered = sorted(rows, key=lambda row: row["ns"])
    fast, slow = ordered[0], ordered[-1]
    gap = slow["ns"] - fast["ns"]
    work = slow["work"]["total"] - fast["work"]["total"]
    space = slow["workspace_bytes"] - fast["workspace_bytes"]
    return gap, (
        f"{case} {size}  {slow['variant']} vs {fast['variant']}  "
        f"{gap/1e6:.3f} ms  {slow['ns']/fast['ns']:.2f}x  "
        f"{work:+} work  {space:+} workspace bytes"
    )


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cases", choices=CASES, nargs="+", default=list(CASES))
    parser.add_argument("--sizes", type=int, nargs="+", default=[4, 7, 8, 16])
    parser.add_argument("--runs", type=int, default=3)
    parser.add_argument("--timeout-ms", type=int, default=15000)
    parser.add_argument("--memory-mib", type=int, default=2048)
    parser.add_argument("--worker", nargs=3, help=argparse.SUPPRESS)
    parser.add_argument("--reverse", action="store_true", help="reverse variant order")
    args = parser.parse_args(argv)
    if args.worker:
        os.environ["RAYON_NUM_THREADS"] = "1"
        case, size, variant = args.worker
        print(json.dumps(trial(case, int(size), variant, args.runs)))
        return 0
    if min(args.sizes) < 2 or min(args.runs, args.timeout_ms, args.memory_mib) < 1:
        parser.error("sizes must be at least two and limits must be positive")
    if sys.platform != "linux" or not hasattr(os, "pidfd_open"):
        parser.error("isolated trials require Linux with pidfd support")
    ranking = []
    failed = False
    for case in args.cases:
        variants = ["base", *CASES[case][1]]
        if args.reverse:
            variants.reverse()
        for size in args.sizes:
            rows = []
            for variant in variants:
                command = [sys.executable, "-B", __file__, "--worker", case, str(size), variant,
                           "--runs", str(args.runs)]
                row = isolated(command, args.timeout_ms, args.memory_mib)
                row.update(
                    case=case, size=size, variant=variant, runs=args.runs,
                    timeout_ms=args.timeout_ms, memory_mib=args.memory_mib,
                )
                print(json.dumps(row), flush=True)
                if row["exit"] or "error" in row:
                    failed = True
                    print(case, size, variant, row.get("error", row["exit"]), file=sys.stderr)
                else:
                    rows.append(row)
            if len(rows) > 1:
                ranking.append(spread(case, size, rows))
    for _, comparison in sorted(ranking, reverse=True):
        print(comparison, file=sys.stderr)
    return int(failed)


if __name__ == "__main__":
    sys.exit(main())
