"""Replay the two-batch example at a caller-selected memory cap."""

import argparse
import json
import subprocess
from pathlib import Path

PIPELINE = Path("planning/tests/data/objectives/pipeline.json")
LABELS = {"baseline": "A first", "overlap": "B first"}


def compare(cap):
    source = json.loads(PIPELINE.read_text())
    source["storage"]["pools"][0]["capacity"] = str(cap)
    result = subprocess.run(
        ["cargo", "run", "--quiet", "--locked", "-p", "icosa-planning", "--bin", "icosa-replay", "--", "-"],
        input=json.dumps(source),
        text=True,
        stdout=subprocess.PIPE,
        check=True,
    )
    return json.loads(result.stdout)


def metric(candidate, key):
    readings = candidate["observations"][0]["metrics"]
    return int(next(r["value"] for r in readings if r["metric"] == key))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "cap", type=int, nargs="?", default=15, help="memory cap in bytes"
    )
    args = parser.parse_args()
    if args.cap < 0:
        parser.error("the cap must be nonnegative")
    report = compare(args.cap)
    print(f"Two batches on one GPU  /  {args.cap} B memory cap\n")
    for row in report["candidates"]:
        ticks = metric(row, "makespan")
        peak = metric(row, {"peak": "hbm"})
        excess = int(row["excess"])
        status = f"{excess} B over cap" if excess else "fits"
        if row["name"] == report["winner"]:
            status = "selected"
        print(f"{LABELS[row['name']]}   {ticks:2} ticks   {peak:2} B peak   {status}")
    if report["winner"] is None:
        print("\nNeither schedule fits.")


if __name__ == "__main__":
    main()
