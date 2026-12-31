"""Time compiled Rust and ISL C scans of the same checked schedules."""

import argparse
import json
import os
import statistics
import subprocess
import tempfile
from pathlib import Path

import islpy as isl

# These fixtures have one parameter N, single-letter statements and one or
# two small coordinates. The C expressions fit int for the inputs below.
CASES = (
    "sparse",
    "residues",
    "mixed",
    "fused",
    "fibers",
    "tiles",
    "whole",
    "ordered",
    "rows",
    "jammed",
)
# The same request in the options of a band with three levels.
ISL_OPTIONS = {
    "jammed": """[N] -> { isolate[[] -> [a,j,i]] : 0 <= a and 4a + 4 <= N;
                [isolate[] -> unroll[2]] }""",
}
RUST = """
fn main() {
    let mut args = std::env::args().skip(1);
    let n: i128 = args.next().unwrap().parse().unwrap();
    let params = std::collections::BTreeMap::from([("N".into(), n)]);
    let Some(batch) = args.next() else { return trace(); };
    let batch: usize = batch.parse().unwrap();
    let mut hash = 0u64;
    let start = std::time::Instant::now();
    for _ in 0..batch {
        run(std::hint::black_box(&params), |s, x| {
            let event = u64::from(s.as_bytes()[0]) ^ (x[0] as u64) << 8
                ^ (x.get(1).copied().unwrap_or(0) as u64) << 32;
            hash = hash.rotate_left(7) ^ event;
        }).unwrap();
    }
    println!("{} {hash}", start.elapsed().as_nanos());
}
"""
CPP = r"""
#include <algorithm>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
using namespace std;
int floord(int x, int d) { return x/d - (x%d < 0); }
#define S(...) emit('S', __VA_ARGS__)
#define A(...) emit('A', __VA_ARGS__)
#define B(...) emit('B', __VA_ARGS__)
#define C(...) emit('C', __VA_ARGS__)
#define D(...) emit('D', __VA_ARGS__)
template<class F> void scan(int N, F emit) {
    /* schedule */
}
int main(int argc, char **argv) {
    int n = atoi(argv[1]);
    if (argc == 2) {
        scan(n, [](char name, int x, int y = INT32_MIN) {
            printf("%c[%d", name, x);
            if (y != INT32_MIN) printf(",%d", y);
            puts("]");
        });
        return 0;
    }
    int batch = atoi(argv[2]);
    uint64_t hash = 0;
    auto start = chrono::steady_clock::now();
    for (int i = 0; i < batch; ++i) {
        asm volatile("" : "+r"(n));
        scan(n, [&](char name, int x, int y = 0) {
            hash = rotl(hash, 7) ^ name ^ (uint64_t(x) << 8) ^ (uint64_t(y) << 32);
        });
    }
    auto elapsed = chrono::steady_clock::now() - start;
    printf("%lld %llu\n", (long long)chrono::duration_cast<chrono::nanoseconds>(elapsed).count(),
           (unsigned long long)hash);
}
"""


def compile_cpp(folder, schedule, label, options=None):
    build = isl.AstBuild.from_context(isl.Set("[N] -> { : }"))
    if options is None:
        node = build.node_from_schedule_map(schedule)
    else:
        band = isl.MultiUnionPwAff.from_union_map(schedule)
        tree = isl.Schedule.from_domain(schedule.domain()).insert_partial_schedule(band)
        band = tree.get_root().child(0).band_set_ast_build_options(isl.UnionSet(options))
        node = build.node_from_schedule(band.get_schedule())
    code = node.to_C_str()
    cpp = folder / "scan.cpp"
    cpp.write_text(CPP.replace("/* schedule */", code))
    worker = folder / label
    subprocess.run(
        [os.getenv("CXX", "clang++"), "-std=c++20", "-O3", cpp, "-o", worker],
        check=True,
    )
    return worker


def compile_scans(folder, tag, programs, baseline):
    schedule = isl.UnionMap((programs / f"{tag}.isl").read_text())
    workers = {"isl": compile_cpp(folder, schedule, "isl", ISL_OPTIONS.get(tag))}
    for label, root in [("icosa", programs), ("baseline", baseline)]:
        if root is None:
            continue
        source = (root / f"{tag}.rs").read_text()
        rust = folder / "scan.rs"
        rust.write_text(source.replace("\nfn main()", "\nfn trace()") + RUST)
        workers[label] = folder / label
        subprocess.run(
            ["rustc", "--edition=2024", "-Awarnings", "-O", rust, "-o", workers[label]],
            check=True,
        )
    return workers


def compare(tag, workers, n, runs):
    traces = [subprocess.check_output([path, str(n)]) for path in workers.values()]
    if not all(trace == traces[0] for trace in traces):
        raise ValueError(f"{tag} N={n}: ordered traces differ")
    events = len(traces[0].splitlines())
    batch = max(1, 500_000 // events)
    samples = {label: [] for label in workers}
    hashes = set()
    labels = list(workers)
    for i in range(runs + 1):
        for label in labels:
            output = subprocess.check_output([workers[label], str(n), str(batch)])
            elapsed, digest = map(int, output.split())
            hashes.add(digest)
            if i:
                samples[label].append(elapsed / batch)
        labels.reverse()
    if len(hashes) != 1:
        raise ValueError(f"{tag} N={n}: timed checksums differ")
    return {
        "case": tag,
        "n": n,
        "events": events,
        "batch": batch,
        "samples_ns": samples,
        "median_ns": {k: statistics.median(v) for k, v in samples.items()},
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--programs", type=Path, default=Path("target/scans"),
                        help="output directory of the scan_programs example")
    parser.add_argument("--baseline", type=Path, help="trusted programs of an earlier revision")
    parser.add_argument("--runs", type=int, default=11)
    args = parser.parse_args()
    if args.runs < 1:
        parser.error("--runs must be positive")
    with tempfile.TemporaryDirectory(dir="target") as tmp:
        for case in CASES:
            binaries = compile_scans(Path(tmp), case, args.programs, args.baseline)
            for size in (8, 128):
                print(json.dumps(compare(case, binaries, size, args.runs)), flush=True)
