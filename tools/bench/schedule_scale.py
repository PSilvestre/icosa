"""Compare warmed access analysis and tree edits in isolated worker processes."""

import argparse
import json
import subprocess
from pathlib import Path
from statistics import median

from count_scale import limits


def measure(args, mode, size):
    try:
        worker = subprocess.run(
            [args.binary, mode, *map(str, size)],
            check=False,
            capture_output=True,
            text=True,
            timeout=args.timeout,
            preexec_fn=limits(args.memory_mib),
        )
    except subprocess.TimeoutExpired:
        return {"error": "timeout", "timeout_s": args.timeout}
    if worker.returncode:
        return {"error": worker.stderr.strip(), "exit": worker.returncode}
    return json.loads(worker.stdout)


def compare(args, modes, *size):
    results = {mode: [] for mode in modes}
    for i in range(args.rounds):
        for mode in reversed(modes) if i % 2 else modes:
            samples = results[mode]
            if samples and "error" in samples[-1]:
                continue
            samples.append(measure(args, mode, size))
    ok = True
    for mode, samples in results.items():
        row = {"mode": mode, "samples": samples}
        if len(size) == 1:
            row["statements"] = size[0]
        else:
            row["filters"], row["depth"] = size
        if "error" in samples[-1]:
            ok = False
        else:
            times = [sample["ns"] for sample in samples]
            typical = median(times)
            row["median_ns"] = typical
            row["mad_ns"] = median(abs(time - typical) for time in times)
        print(json.dumps(row), flush=True)
    return ok


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--binary", type=Path, default=Path("target/release/examples/flow_scale")
    )
    parser.add_argument("--sizes", type=int, nargs="+", default=[16, 64, 256, 1397])
    parser.add_argument("--rounds", type=int, default=5)
    parser.add_argument("--timeout", type=int, default=120)
    parser.add_argument("--memory-mib", type=int, default=8192)
    args = parser.parse_args()
    if args.rounds < 1 or min(args.sizes) < 2:
        parser.error("need at least one round and two statements")
    results = [compare(args, ("sparse", "dense"), size) for size in args.sizes]
    for depth in (1, 8):
        for filters in (4, 16):
            results.append(compare(args, ("batch", "individual"), filters, depth))
    return 0 if all(results) else 1


if __name__ == "__main__":
    raise SystemExit(main())
