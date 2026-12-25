"""Measure saved solves and optional finite allocation lifetimes as JSON lines."""

import argparse
import json
from copy import deepcopy
from pathlib import Path
from statistics import median
from time import perf_counter

import icosa as ic
from lifetimes import analyze


def _storage(saved, times, profile, limit):
    domain = ic.Set(saved["problem"]["domain"])
    rules = saved["problem"]["rules"]
    [options] = saved["solver"].values()
    params = profile.get("params")

    def pairs(text):
        relation = ic.Relation(text)
        ic.Problem(domain, relation)  # Reject unknown endpoints before restriction.
        for (a, x), (b, y) in relation.restrict(domain, domain).pairs(
            params, limit=limit
        ):
            yield (a, tuple(x)), (b, tuple(y))

    ordered = times.pairs(params, limit=limit)
    ordered.sort(key=lambda pair: pair[1][1])
    events = ((name, tuple(coords)) for (name, coords), _ in ordered)
    required = (
        edge
        for rule in rules
        if rule["kind"] == "before"
        for edge in pairs(rule["pairs"])
    )
    allocations = (
        (a, b, group["bytes"])
        for group in profile["allocations"]
        for a, b in pairs(group["pairs"])
    )
    near = (
        edge
        for rule in rules + options["goals"]["preferences"]
        if rule["kind"] == "near"
        for edge in pairs(rule["pairs"])
    )
    return analyze(events, required, allocations, near)


def measure(saved, *, repeat=1, storage=None, limit=100_000):
    """Time reading and solving alone. Enumeration errors and failed legality checks are fatal."""
    if repeat < 1:
        raise ValueError("repeat must be positive")
    source = json.dumps(saved)
    samples = []
    for _ in range(repeat):
        start = perf_counter()
        case = ic.Case.from_json(source)
        request = case.request()
        try:
            schedule = request.run(lambda: case.problem.solve(case.solver))
        except (ic.Limit, ic.Stalled, ic.Exhausted, ic.Cycle) as error:
            return {
                "outcome": type(error).__name__,
                "reason": str(error),
                "work": request.stats["total"],
                "peak_workspace_bytes": request.peak_workspace_bytes,
            }
        samples.append((perf_counter() - start) * 1000)

    report = {
        "outcome": "ok",
        "replay_ms": round(median(samples), 3),
        "work": request.stats["total"],
        "peak_workspace_bytes": request.peak_workspace_bytes,
    }
    bands = schedule.bands()
    if bands:
        report["band_starts"] = [band.levels.start for band in bands]
        report["parallel"] = [flag for band in bands for flag in band.coincident]
    if storage is not None:
        report.update(_storage(saved, schedule.map(), storage, limit))
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cases", nargs="+", type=Path, help="saved solves")
    parser.add_argument("--repeat", type=int, default=1)
    parser.add_argument(
        "--storage", type=Path, help="JSON with params and allocation pairs"
    )
    parser.add_argument(
        "--limit", type=int, default=100_000, help="pair limit per enumerated relation"
    )
    parser.add_argument(
        "--fusion",
        choices=["auto", "joint", "separate"],
        help="also try this affine fusion mode",
    )
    parser.add_argument(
        "--simplify",
        action="store_true",
        help="also try equivalent scoped rules (needs islpy)",
    )
    args = parser.parse_args()
    storage = json.loads(args.storage.read_text()) if args.storage else None

    def run(path, label, data, **extra):
        metrics = measure(data, repeat=args.repeat, storage=storage, limit=args.limit)
        print(
            json.dumps({"case": str(path), "variant": label, **extra, **metrics}),
            flush=True,
        )

    for path in args.cases:
        saved = json.loads(path.read_text())

        run(path, "saved", saved)
        if args.fusion:
            variant = deepcopy(saved)
            [options] = variant["solver"].values()
            if "fusion" not in options:
                parser.error("--fusion requires an affine solver")
            options["fusion"] = args.fusion
            run(path, args.fusion, variant)
        if args.simplify:
            from simplify import simplify

            start = perf_counter()
            variant = simplify(saved)
            elapsed = (perf_counter() - start) * 1000
            label = "simplified" if variant != saved else "unchanged"
            run(path, label, variant, simplify_ms=round(elapsed, 3))


if __name__ == "__main__":
    main()
