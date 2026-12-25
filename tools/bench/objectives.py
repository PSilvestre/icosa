"""Compare bounded schedule search with exhaustive ranking on small workloads."""

import argparse
import json
from pathlib import Path
from statistics import median
from time import perf_counter

import icosa as ic

DATA = Path(__file__).resolve().parents[2] / "planning/tests/data/objectives"
PIPELINE = DATA / "pipeline.json"
# Each row gives the makespan, memory-time, worst send wait and physical peak.
REFERENCE = {"baseline": (13, 87, 2, 9), "overlap": (10, 85, 0, 15)}


def _check(report, capacity, peak_first, winner):
    expected = {}
    for name, (time, area, wait, peak) in REFERENCE.items():
        scores = [time, area, wait]
        if peak_first:
            scores.insert(0, peak)
        expected[name] = (scores, max(0, peak - capacity))
    actual = {
        row["name"]: (list(map(int, row["scores"])), int(row["excess"]))
        for row in report["candidates"]
    }
    if report["winner"] != winner or actual != expected:
        raise AssertionError((capacity, winner, expected, report))


def measure(repeat=3):
    """Time ranking in round-robin order and check every result."""
    if repeat < 1:
        raise ValueError("repeat must be positive")
    cases = [
        (8, False, None),
        (9, False, "baseline"),
        (14, False, "baseline"),
        (15, False, "overlap"),
        (15, True, "baseline"),
    ]
    samples = {case: [] for case in cases}
    request = json.loads(PIPELINE.read_text())
    tiers = request["tiers"]
    for _ in range(repeat):
        for case in cases:
            capacity, peak_first, _winner = case
            request["storage"]["pools"][0]["capacity"] = str(capacity)
            request["tiers"] = [{"worst": {"peak": "hbm"}}, *tiers] if peak_first else tiers
            source = json.dumps(request)
            start = perf_counter()
            response = ic.rank(source)
            samples[case].append((perf_counter() - start) * 1000)
            _check(json.loads(response), *case)
    for (capacity, peak_first, winner), times in samples.items():
        yield {
            "capacity": capacity,
            "first": "peak" if peak_first else "makespan",
            "winner": winner,
            "rank_ms": round(median(times), 3),
        }


def _interleave(chains):
    """Emit every order preserving the events within each chain."""
    if not any(chains):
        yield ()
    for i, chain in enumerate(chains):
        if chain:
            rest = (*chains[:i], chain[1:], *chains[i + 1:])
            for tail in _interleave(rest):
                yield (chain[0], *tail)


def _seeds(stages, batches):
    chains = tuple(tuple(stage + batch for stage in stages) for batch in batches)
    for index, names in enumerate(_interleave(chains)):
        pieces = "; ".join(f"{name}[] -> [{i}]" for i, name in enumerate(names))
        yield {"name": str(index), "source": {"schedule_map": "{" + pieces + "}"}}


def _cost(result):
    return int(result["excess"]), *map(int, result["scores"])


def search(attempts):
    """Compare local improvements with exhaustive ranking on the same model."""
    request = json.loads(PIPELINE.read_text())
    seeds = list(_seeds(("Prepare", "Send", "Wait", "Finish"), "AB"))
    for lanes in [(1, 1, 1), (2, 1, 1), (2, 2, 1)]:
        request["machine"]["timed"]["resources"]["capacities"] = dict(zip(("gpu", "link", "host"), lanes))
        for cap in (8, 9, 14, 15):
            request["storage"]["pools"][0]["capacity"] = str(cap)
            request["call"]["rank"]["candidates"] = seeds
            ranking = json.loads(ic.rank(json.dumps(request)))
            optimum = min(map(_cost, ranking["candidates"]))
            improved = matched = 0
            for seed in seeds:
                spec = dict(request, call={"improve": {"seed": seed, "search": {"attempts": attempts}}})
                result = json.loads(ic.rank(json.dumps(spec)))
                best = _cost(result["best"])
                initial = _cost(result["initial"])
                if not optimum <= best <= initial or (result["winner"] is None) != (best[0] > 0):
                    raise AssertionError((seed, lanes, cap, optimum, initial, best))
                improved += best < initial
                matched += best == optimum
            yield {
                "lanes": lanes, "capacity": cap, "starts": len(seeds),
                "improved": improved, "matched": matched, "optimum": optimum,
            }


def quality(budgets):
    """Measure each attempt budget on all legal three-chain starting orders."""
    request = json.loads((DATA / "chains.json").read_text())
    seeds = list(_seeds("PSC", "ABC"))
    ranked = json.loads(ic.rank(json.dumps(dict(request, call={"rank": {"candidates": seeds}}))))
    baseline = {row["name"]: _cost(row) for row in ranked["candidates"]}
    optimum = min(baseline.values())
    # One GPU must run every prepare and consume event. This bounds all orders.
    tasks = request["machine"]["timed"]["resources"]["tasks"].values()
    lower_bound = sum(task["duration"] for task in tasks if "gpu" in task["demands"])
    if len(baseline) != 1680 or optimum != (0, lower_bound):
        raise AssertionError((len(baseline), optimum, lower_bound))

    for lookahead in (False, True):
        previous = baseline.copy()
        for attempts in sorted(set(budgets)):
            config = {"attempts": attempts, "lookahead": lookahead}
            matched = work = improved = 0
            for seed in seeds:
                spec = dict(request, call={"improve": {"seed": seed, "search": config}})
                report = json.loads(ic.rank(json.dumps(spec)))
                name = seed["name"]
                best = _cost(report["best"])
                if not optimum <= best <= previous[name] or _cost(report["initial"]) != baseline[name]:
                    raise AssertionError((config, name, optimum, previous[name], best))
                if report["winner"] is None or len(report["trials"]) > attempts:
                    raise AssertionError((config, name, report))
                previous[name] = best
                matched += best == optimum
                improved += best < baseline[name]
                work += report["work"]
            yield {
                "lookahead": lookahead, "attempts": attempts, "starts": len(seeds),
                "improved": improved, "matched": matched, "optimum": optimum,
                "mean_work": round(work / len(seeds), 1),
            }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repeat", type=int, default=3)
    sweep = parser.add_mutually_exclusive_group()
    sweep.add_argument("--search", type=int, metavar="ATTEMPTS")
    sweep.add_argument("--quality", type=int, nargs="+", metavar="ATTEMPTS")
    args = parser.parse_args()
    if args.quality:
        rows = quality(args.quality)
    elif args.search is not None:
        rows = search(args.search)
    else:
        rows = measure(args.repeat)
    for row in rows:
        print(json.dumps(row))
