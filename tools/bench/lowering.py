"""Count visits in emitted Rust. Optionally compare them with the programs of an earlier revision."""

import argparse
import json
import re
import subprocess
import tempfile
from pathlib import Path


COUNTERS = "static COUNTS:[std::sync::atomic::AtomicU64;3]=[const{std::sync::atomic::AtomicU64::new(0)};3];\n"
REPORT = 'for c in &COUNTS { eprint!("{} ",c.load(std::sync::atomic::Ordering::Relaxed)); }\n'


def count(index):
    return f"COUNTS[{index}].fetch_add(1,std::sync::atomic::Ordering::Relaxed);"


def instrument(source):
    """Count levels, coordinates and tests. A test of the parameters is no part of a scan."""
    lines = []
    for line in source.splitlines():
        text = line.strip()
        if text.startswith("if ") and not text.startswith("if ["):
            lines.append(count(2))
        lines.append(line)
        if axis := re.match(r"for ([tx])\d+ in ", text):
            lines.append(count("tx".index(axis[1])))
    return "\n".join(lines)


def measure(source, directory, params):
    code, driver = source.read_text().split("\nfn main", 1)
    end = driver.rindex("}")
    path = directory / "scan.rs"
    path.write_text(COUNTERS + instrument(code) + "\nfn main" + driver[:end] + REPORT + "}\n")
    binary = directory / "scan"
    subprocess.run(["rustc", "--edition=2024", "-Awarnings", path, "-o", binary], check=True)
    runs = []
    for n in params:
        run = subprocess.run([binary, str(n)], capture_output=True, text=True, check=True)
        runs.append((run.stdout, tuple(map(int, run.stderr.split()))))
    return len(code.encode()), runs


def compare(programs, directory):
    trace = None
    for mode in ("whole", "ordered"):
        size, [(output, (times, coords, checks))] = measure(
            programs / f"{mode}.rs", directory, [8])
        if trace is not None and trace != output:
            raise ValueError(f"trace mismatch for {mode}")
        trace = output
        print(json.dumps(dict(mode=mode, source_bytes=size, time_visits=times,
                              coordinate_visits=coords, checks=checks, events=len(trace.splitlines()))))


def regression(baseline, programs, directory):
    params = [-4, 0, 1, 5, 8]
    sources = sorted(baseline.glob("*.rs"))
    if not sources or baseline.resolve() == programs.resolve():
        raise ValueError("supply a separate directory of saved programs")
    for path in sources:
        before, old = measure(path, directory, params)
        after, new = measure(programs / path.name, directory, params)
        for n, (expected, counts), (trace, current) in zip(params, old, new, strict=True):
            if expected != trace or any(x > y for x, y in zip(current, counts)):
                raise ValueError(f"{path.name} N={n}: trace or scan regression {counts} -> {current}")
        print(json.dumps(dict(program=path.stem, before=before, after=after, inputs=len(params))))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--programs", type=Path, default=Path("target/scans"),
                        help="output directory of the scan_programs example")
    parser.add_argument("--baseline", type=Path, help="trusted programs of an earlier revision")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(dir="target") as tmp:
        if args.baseline:
            regression(args.baseline, args.programs, Path(tmp))
        else:
            compare(args.programs, Path(tmp))
