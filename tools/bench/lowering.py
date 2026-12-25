"""Count visits in emitted Rust and optionally compare saved test drivers."""

import argparse
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path

# Saved drivers with another name than the current driver of the same policy.
RENAMED = {
    "generated-bounds-true.rs": "generated-ordered.rs",
    "generated-merged-false.rs": "generated-whole.rs",
}


def is_test(line):
    # Neither the choice of an integer type nor a helper function is part of a scan.
    return (
        line.startswith("if ")
        and not line.startswith("if true ")
        and (line.endswith("{") or "{ emit(" in line)
    )


def instrument(source):
    lines = []
    for line in source.splitlines():
        if is_test(line):
            lines.append("checks+=1;")
        if line == "Ok(())":
            lines.append('eprintln!("{times} {coords} {checks}");')
        lines.append(line)
        if line.strip() == "let _=&mut emit;":
            lines.append("let (mut times,mut coords,mut checks)=(0,0,0);")
        axis = re.match(r"(?:for |\{ let |while let Some\()([tx])\d+\b", line)
        if axis:
            lines.append("times+=1;" if axis[1] == "t" else "coords+=1;")
    return "\n".join(lines)


def measure(source, directory, params):
    code, driver = source.read_text().split("\nfn main", 1)
    path = directory / "scan.rs"
    path.write_text(instrument(code) + "\nfn main" + driver)
    binary = directory / "scan"
    subprocess.run(["rustc", "--edition=2024", "-Awarnings", path, "-o", binary], check=True)
    runs = []
    for n in params:
        run = subprocess.run([binary, str(n)], capture_output=True, text=True, check=True)
        times, coords, checks = map(int, run.stderr.split())
        runs.append((run.stdout, (times, coords, checks)))
    return len(code.encode()), runs


def compare(directory):
    trace = None
    for mode in ("whole", "ordered"):
        size, [(output, (times, coords, checks))] = measure(
            Path(f"target/generated-{mode}.rs"), directory, [8])
        if trace is not None and trace != output:
            raise ValueError(f"trace mismatch for {mode}")
        trace = output
        print(json.dumps(dict(mode=mode, source_bytes=size, time_visits=times,
                              coordinate_visits=coords, checks=checks, events=len(trace.splitlines()))))


def regression(baseline, directory):
    params = [-4, 0, 1, 5, 8]
    sources = sorted(baseline.glob("generated-*.rs"))
    if not sources or baseline.resolve() == Path("target").resolve():
        raise ValueError("supply a separate directory of saved generated-*.rs drivers")
    for path in sources:
        before, old = measure(path, directory, params)
        after, new = measure(
            Path("target") / RENAMED.get(path.name, path.name), directory, params
        )
        for n, (expected, counts), (trace, current) in zip(params, old, new, strict=True):
            if expected != trace or any(x > y for x, y in zip(current, counts)):
                raise ValueError(f"{path.name} N={n}: trace or scan regression {counts} -> {current}")
        print(json.dumps(dict(driver=path.name, before=before, after=after, inputs=len(params))))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--baseline", type=Path, help="directory of trusted generated-*.rs drivers")
    args = parser.parse_args()
    tests = ["cargo", "test", "--locked", "--test", "loops"]
    if not args.baseline:
        tests.append("both_splits_preserve_guarded_traces")
    subprocess.run(tests, check=True, stdout=sys.stderr)
    with tempfile.TemporaryDirectory(dir="target") as tmp:
        if args.baseline:
            regression(args.baseline, Path(tmp))
        else:
            compare(Path(tmp))
