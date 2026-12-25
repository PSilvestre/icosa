"""Run from each checkout with the same examples/footprint.rs and this script.

    cargo test --locked --test loops
    python3 tools/bench/footprint.py > target/footprint.jsonl
    python3 tools/bench/footprint.py --allocations > target/retained.jsonl

Requires Python 3.11 and GNU binutils. Times are totals for each batch.
Retained bytes exclude prepared inputs, including rows shared with union pieces.
"""

import argparse
import json
import os
import re
import statistics
import subprocess
import tomllib
from collections import defaultdict
from pathlib import Path

OUT = Path("target/footprint")
CARGO = ["cargo", "build", "--locked", "--release", "--target-dir"]
RUSTC = ["rustc", "--edition=2024", "-O", "-Ccodegen-units=1", "--crate-type=lib", "--emit=obj"]

# Force one instantiation without linking the test's CLI and trace printer.
WRAPPER = """
pub fn scan(params: &std::collections::BTreeMap<String, i128>, emit: fn(&str, &[i128]))
    -> Result<(), &'static str> { run(params, emit) }
"""


def report(**fields):
    print(json.dumps(fields), flush=True)


def lifetimes(allocations):
    target = OUT / "instrumented" if allocations else OUT
    features = ["--features", "allocation-metrics"] if allocations else []
    subprocess.run([*CARGO, target, "--example", "footprint", *features], check=True)
    output = subprocess.check_output([target / "release/examples/footprint"], text=True)
    for line in output.splitlines():
        row = json.loads(line)
        if "batch_ns" in row:
            row["median_ns_per_item"] = statistics.median(row["batch_ns"]) / row["batch"]
        report(**row)


def text_bytes(path):
    sections = subprocess.check_output(["size", "-A", "-d", path], text=True)
    total = sum(int(n) for n in re.findall(r"^\.text\S*\s+(\d+)", sections, re.M))
    if not total:
        raise ValueError(f"no native text sections in {path}")
    return total


def repeated_paths(path):
    # Same demangled path suggests multiple instantiations, not identical code.
    symbols = subprocess.check_output(["nm", "-S", "-C", "--defined-only", path], text=True)
    groups = defaultdict(list)
    for line in symbols.splitlines():
        fields = line.split(maxsplit=3)
        if len(fields) == 4 and fields[2] in ("t", "T", "W"):
            name = re.sub(r"::h[0-9a-f]{16}$", "", fields[3])
            name = re.sub(r"::<[^<>]*>$", "", name)
            groups[name].append(int(fields[1], 16))
    repeated = [(sum(sizes), len(sizes), name) for name, sizes in groups.items() if len(sizes) > 1]
    for size, count, name in sorted(repeated, reverse=True)[:10]:
        report(symbol_path=name, instances=count, symbol_bytes=size)


def sizes(drivers):
    # Disable LTO for the archive only so binutils sees machine code even on
    # targets where Cargo would otherwise store only LLVM bitcode.
    subprocess.run([*CARGO, OUT, "--lib", "--config", 'profile.release.lto="off"'], check=True)
    library = OUT / "release/libicosa.rlib"
    report(library=str(library), lto="off", text_bytes=text_bytes(library))
    repeated_paths(library)

    for driver in drivers:
        code, separator, _ = driver.read_text().partition("\nfn main")
        if not separator or "pub fn run(" not in code:
            raise ValueError(f"expected standalone generated scan in {driver}")
        obj = OUT / driver.with_suffix(".o").name
        subprocess.run([*RUSTC, "-", "-o", obj], input=code + WRAPPER, text=True, check=True)
        report(scan=str(driver), source_bytes=len(code.encode()), object_bytes=obj.stat().st_size,
               text_bytes=text_bytes(obj))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--allocations", action="store_true", help="only measure retained heap bytes")
    parser.add_argument("drivers", nargs="*", type=Path, help="generated scan drivers from tests/loops.rs")
    args = parser.parse_args()
    profile = tomllib.loads(Path("Cargo.toml").read_text())["profile"]["release"]
    overrides = {k: v for k, v in os.environ.items()
                 if k.startswith("CARGO_PROFILE_RELEASE_") or k.endswith("RUSTFLAGS")}
    report(rustc=subprocess.check_output(["rustc", "-Vv"], text=True).strip(), release=profile,
           overrides=overrides, allocation_metrics=args.allocations, scan_flags=RUSTC[1:])
    lifetimes(args.allocations)
    if not args.allocations:
        cases = ("sparse", "fused", "tiles")
        sizes(args.drivers or [Path(f"target/generated-{case}.rs") for case in cases])
