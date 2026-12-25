"""Run the same integer problems through isolated, self-checking workers."""

import argparse
import hashlib
import json
import math
import os
import platform
import re
import statistics
import subprocess
import sys
from itertools import product
from pathlib import Path

DEFAULT_OPS = (
    "empty",
    "infeasible",
    "sample",
    "lexmin",
    "lexbox",
    "lexfrac",
    "lexdense",
    "farkas",
    "equal",
    "union",
    "intersection",
    "difference",
    "project",
    "offsets",
    "schedule",
    "stencil",
)
ENGINES = ("icosa", "pluto", "feautrier", "isl", "mlir")
RUST_ONLY = ("prepare", "execute", "row", "affine", "construct", "verify", "lower", "dense")
SCHEDULES = ("schedule", "stencil", "star", "fanout", "tiles", "cycle")
OPS = DEFAULT_OPS + RUST_ONLY + SCHEDULES[2:]
RUST = ("icosa", "pluto", "feautrier")


def chain(n, coefficient, shape, degree):
    domain = "; ".join(f"S{i}[t] : 0<=t<T" for i in range(n))
    links = [(i, i + 1) for i in range(n - 1)]
    if shape == "star":
        links = [(0, i) for i in range(1, n)]
    elif shape == "fanout":
        links = [(i, j) for i in range(n) for j in range(i + 1, min(n, i + degree + 1))]
    edges = "; ".join(f"S{i}[t] -> S{j}[t]" for i, j in links)
    near = f"S0[t] -> S{n - 1}[t-{coefficient}]"
    if shape == "cycle":
        edges += f"; S{n - 1}[t] -> S0[t+1]"
    if shape == "tiles":
        edges = "; ".join(f"S{i}[t] -> S{i + 1}[{coefficient}*t]" for i in range(0, n - 1, 2))
        near = edges
    return "".join(f"[T] -> {{ {s} }}\n" for s in (domain, edges, near))


def matrix(n, rows):
    text = [f"{n} {len(rows)}"]
    for kind, terms, constant in rows:
        text.append(
            " ".join(
                [kind[0], *(str(terms.get(i, 0)) for i in range(n)), str(constant)]
            )
        )
    return "\n".join(text)


def syntax(n, rows):
    expressions = []
    for kind, terms, constant in rows:
        expr = "".join(f"{a:+}*x{i}" for i, a in terms.items()).lstrip("+")
        expressions.append(f"{expr}{constant:+} {kind} 0")
    axes = ",".join(f"x{i}" for i in range(n))
    return "{ [" + axes + "] : " + " and ".join(expressions) + " }"


def workload(op, n, coefficient, degree=2):
    if op in ("prepare", "execute", "affine", "row", "dense"):
        return f"{n}\n"
    if op == "farkas":
        return f"{n}\n{coefficient}\n"
    if op in ("lexbox", "lexfrac", "lexdense"):
        if op == "lexbox":
            rows = [(">=", {i: sign}, 0 if sign == 1 else 20)
                    for i in range(n) for sign in (1, -1)]
            answer = [0] * n
        elif op == "lexfrac":
            # Each rational (1/2, 0) becomes (1, -1) on the integer lattice.
            rows = []
            for i in range(0, n - 1, 2):
                rows.extend([(">=", {i: 2, i+1: 1}, -1), (">=", {i+1: -1}, 0),
                             (">=", {i: -1}, 10), (">=", {i+1: 1}, 5)])
            answer = [1, -1] * (n // 2)
            if n % 2:
                rows.append(("=", {n-1: 1}, 0))
                answer.append(0)
        else:
            # n*k*x_i + sum(x) >= 1 and x_i <= 1 imply all integer x_i >= 0.
            rows = [(">=", {j: 1 + n * coefficient * (i == j) for j in range(n)}, -1)
                    for i in range(n)]
            rows.extend((">=", {i: -1}, 1) for i in range(n))
            answer = [0] * (n - 1) + [1]
        text, packed = syntax(n, rows), matrix(n, rows)
        return "\n".join([text, text, " ".join(map(str, answer)), packed, packed]) + "\n"
    if op in ("schedule", "construct", "verify", "lower", "star", "fanout", "tiles", "cycle"):
        return chain(n, coefficient, op, degree)
    if op == "stencil":
        domain = f"{{ S[i,j] : 0 <= i < {n} and 0 <= j < {n} }}"
        edges = "{ S[i,j] -> S[i,j+1]; S[i,j] -> S[i+1,j-1] }"
        return f"{domain}\n{edges}\n{edges}\n"
    if op == "offsets":
        # Feasibility at zero locality cost for the same schedule family.
        rows = [(">=", {0: 1}, 0), (">=", {n - 1: -1}, 4)]
        rows.extend((">=", {i: 1, i - 1: -1}, 0) for i in range(1, n))
        rows.append(("=", {n - 1: 1, 0: -1}, -coefficient))
        text, packed = syntax(n, rows), matrix(n, rows)
        return (
            "\n".join([text, text, str(coefficient <= 4).lower(), packed, packed])
            + "\n"
        )
    # A staircase and the same staircase with its first layer removed.
    width = n * coefficient + 8
    steps = [(">=", {i: 1, i - 1: -1}, -coefficient) for i in range(1, n)]
    common = [*steps, (">=", {n - 1: -1}, width)]
    a = [(">=", {0: 1}, 0), *common]
    b = [(">=", {0: 1}, -1), *common]
    if op == "infeasible":
        # The last equality requires twice an integer to be odd.
        a.append(("=", {0: 2, n - 1: -2}, 2 * (n - 1) * coefficient + 1))
    expected = {
        "empty": "false",
        "lexmin": " ".join(str(i * coefficient) for i in range(n)),
        "infeasible": "true",
        "sample": "true",
        "equal": "false",
    }
    sets = {"union": a, "intersection": b, "difference": [("=", {0: 1}, 0), *common]}
    matrices = [matrix(n, a), matrix(n, b)]
    if op in sets:
        expected[op] = syntax(n, sets[op])
        matrices.append(matrix(n, sets[op]))
    if op == "project":
        rows = [(">=", {0: 1}, -coefficient)]
        rows.extend(
            (kind, {i - 1: v for i, v in terms.items()}, c)
            for kind, terms, c in common[1:]
        )
        expected[op] = syntax(n - 1, rows)
    return "\n".join([syntax(n, a), syntax(n, b), expected[op], *matrices]) + "\n"


def workers(instrumented=False):
    root = Path("target/instrumented" if instrumented else "target")
    rust = Path(os.getenv("POLY_WORKER", root / "release/examples/measure"))
    native = Path(os.getenv("NATIVE_WORKER", root / ("native" if instrumented else "bench/native")))
    return {engine: rust if engine in RUST else native for engine in ENGINES}


def run(engine, op, data, args, batch, binaries=None):
    if op in (*RUST_ONLY, "farkas") and engine != "icosa":
        return {"status": "unsupported"}
    if op.startswith("lex"):
        op = "lexmin"
    if op in SCHEDULES:
        op = engine if engine in ("pluto", "feautrier") else "schedule"
    if engine == "mlir" and op in ("schedule", "project"):
        return {"status": "unsupported"}
    worker = (binaries or workers())[engine]
    cmd = [worker] if engine in RUST else [worker, engine]
    try:
        proc = subprocess.run(
            [*cmd, op, str(args.runs), str(batch)],
            input=data,
            capture_output=True,
            text=True,
            check=False,
            timeout=args.timeout,
        )
    except subprocess.TimeoutExpired:
        return {"status": "timeout"}
    if proc.returncode or len(proc.stdout.splitlines()) != args.runs:
        return {
            "status": "error",
            "exit": proc.returncode,
            "detail": proc.stderr[-500:],
        }
    times = [int(t) / batch for t in proc.stdout.splitlines()]
    return {
        "status": "ok",
        **{k: int(v) for k, v in re.findall(r"(\w+)=(\d+)", proc.stderr)},
        "samples_ns": times,
        "median_ns": statistics.median(times),
        "p95_ns": sorted(times)[math.ceil(0.95 * len(times)) - 1],
    }


def version(*cmd):
    return subprocess.check_output(cmd, text=True).strip()


def rotation(engines, index):
    """Give each engine a turn in each position, then reverse the order."""
    cycle, start = divmod(index, len(engines))
    order = engines[start:] + engines[:start]
    return order[::-1] if len(engines) > 2 and cycle % 2 else order


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rounds", type=int, default=1, help="full passes with rotating engine order")
    parser.add_argument("--runs", type=int, default=11, help="timed batches per worker per round")
    parser.add_argument("--batch", type=int)
    parser.add_argument("--timeout", type=float, default=10)
    parser.add_argument("--ops", choices=OPS, nargs="+", default=DEFAULT_OPS)
    parser.add_argument("--engines", choices=ENGINES, nargs="+", default=ENGINES)
    parser.add_argument("--sizes", type=int, nargs="+")
    parser.add_argument("--coefficient", type=int, default=3)
    parser.add_argument(
        "--output", type=Path, default=Path("target/bench/results.jsonl")
    )
    parser.add_argument("--degree", type=int, default=2, help="forward neighbours in fanout graphs")
    parser.add_argument("--build", choices=["time", "allocations"])
    args = parser.parse_args()
    if (
        (args.batch is not None and args.batch < 1)
        or args.runs < 1
        or args.rounds < 1
        or args.timeout <= 0
        or args.coefficient < 1
        or args.degree < 1
        or min(args.sizes or [2]) < 2
    ):
        parser.error("positive settings and sizes of at least two required")
    if set(args.engines) <= {"pluto", "feautrier"} and not set(args.ops).intersection(SCHEDULES):
        parser.error("select a scheduling workload")
    if "mlir" in args.engines and 2 * max(args.sizes or [256]) * args.coefficient + 8 >= 2**63:
        parser.error("generated constants must fit the MLIR signed 64-bit input format")
    native = any(engine not in RUST for engine in args.engines)
    if args.build:
        subprocess.run(["bash", "tools/bench/build.sh", args.build, "all" if native else "rust"], check=True)
    binaries = workers(args.build == "allocations")
    paths = {binaries[engine] for engine in args.engines}
    hashes = {path: hashlib.sha256(path.read_bytes()).hexdigest() for path in paths}
    meta = {
        "host": platform.platform(),
        "rust": version("rustc", "--version"),
        "revision": version("git", "rev-parse", "HEAD"),
        "dirty": bool(version("git", "status", "--porcelain")),
        "runs": args.runs,
        "workers": os.getenv("RAYON_NUM_THREADS"),
        "timeout_s": args.timeout,
    }
    if native:
        meta.update(isl=version(binaries["isl"], "--version"),
                    cpp=version(os.getenv("CXX", "clang++"), "--version").splitlines()[0],
                    mlir=version("git", "-C", "references/fpl", "rev-parse", "HEAD"),
                    llvm=version("llvm-config", "--version"))
    args.output.parent.mkdir(exist_ok=True, parents=True)
    failed = False
    with args.output.open("w") as out:
        for index, op in product(range(args.rounds), args.ops):
            engines = [e for e in args.engines if op in SCHEDULES or e not in ("pluto", "feautrier")]
            if not engines:
                continue
            order = rotation(engines, index)
            for n in args.sizes or ([4, 16, 64, 256] if op in SCHEDULES else [2, 4, 8]):
                data = workload(op, n, args.coefficient, args.degree)
                batch = args.batch or (1 if op in (*SCHEDULES, "lower", "construct", "verify", "dense", "execute", "prepare") else 32)
                for position, engine in enumerate(order, 1):
                    result = run(engine, op, data, args, batch, binaries)
                    result["worker_sha256"] = hashes[binaries[engine]]
                    row = dict(
                        meta,
                        round=index + 1,
                        position=position,
                        op=op,
                        batch=batch,
                        engine=engine,
                        size=n,
                        degree=args.degree if op == "fanout" else None,
                        coefficient=args.coefficient,
                        coefficient_bits=args.coefficient.bit_length(),
                        input_sha256=hashlib.sha256(data.encode()).hexdigest(),
                        **result,
                    )
                    print(json.dumps(row), file=out, flush=True)
                    display = (
                        f"{row['median_ns'] / 1000:.2f} us"
                        if "median_ns" in row
                        else row["status"]
                    )
                    print(f"{op:14} {n:5} {engine:8} {display}", flush=True)
                    failed |= row["status"] in ("error", "timeout")
    return int(failed)


if __name__ == "__main__":
    sys.exit(main())
