# Benchmarks

Run the [commands below](#reproduce) on the same machine and revision.
Measure schedule construction separately from the execution of generated
loops. The former times the scheduler, while the latter measures the code
that visits each iteration.

## Schedule quality

Use `tools/bench/orders.py` to compare two-stage pipelines. Each value
produced by `A[i]` must be available before `B[i]` runs. Compare which
axis can run in parallel and how many values wait for their consumer.

## Counting

Use `tools/bench/count_scale.py` to time counting across input sizes.
Run the same cases with `--barvinok` for comparison. Record timeouts
separately from completed measurements.

### Projection trials

Build the `projection_trial` example with diagnostics enabled. Use the same
seed, work budget and memory limit for each method. A trial that exhausts
a limit makes the command fail. Inspect the reported cases to distinguish
a resource limit from a wrong result.

## Reproduce

The comparisons need Python 3, a C++ compiler, LLVM with `llvm-config`, ISL
with its headers, and islpy-barvinok. Run the Python commands in an
environment with the local Icosa wheel and islpy-barvinok installed.
Pin the shell to one available core with `taskset` before running the commands.

```sh
export RAYON_NUM_THREADS=1
just bench-build
just bench --ops schedule stencil star fanout tiles cycle --sizes 8 64 256 \
    --engines pluto isl --rounds 12 --runs 5 --batch 1 --timeout 45
just bench --ops empty lexmin lexfrac lexdense difference --sizes 4 16 \
    --engines icosa isl mlir --rounds 12 --runs 5 --batch 16
just scans --runs 24
python3 -B tools/bench/orders.py
python3 -B tools/bench/count_scale.py --runs 3 --timeout-ms 15000
python3 -B tools/bench/count_scale.py --barvinok --timeout-ms 60000
RUSTFLAGS="--cfg icosa_diagnostics" cargo build --release --locked --example projection_trial
for suite in quick stress; do
    python3 -B tools/bench/count_scale.py --projection target/release/examples/projection_trial \
        --suite "$suite" --runs 1 --seed 4321 --budget 65536 --memory-mib 1024 --timeout-ms 12000
done
```

Every worker checks its answer against a known result or an independent
library, and a wrong answer stops the run.

## Equivalent inputs

Run on Linux with pidfd support. Pin the driver to one available core for
timing comparisons. Repeat with `--reverse` to change the order of the trials.

```sh
just python-test
target/python/venv/bin/python -B tools/bench/invariance.py --sizes 4 7 8 16 --runs 5 >target/invariance.jsonl
target/python/venv/bin/python -B tools/bench/invariance.py --cases flow overlap --sizes 32 64 128 --runs 5
target/python/venv/bin/python -B tools/bench/invariance.py --cases difference --sizes 512 1024 --runs 5
```

The driver changes statement names and clause order in flow and scheduling,
represents deleted intervals as points or bounds, and varies coordinates,
constraints and affine expressions in counting and projection. It checks flow
edges and live values, schedule legality and injectivity, and set or count
answers after every call.

Each variant runs in a fresh process. The samples exclude setup, one warmup
and validation. JSON lines include the median, median absolute deviation,
individual times in nanoseconds, final request counters and peak workspace.
CPU time and peak RSS cover the whole process. The ranking on stderr compares
the slowest and fastest variants by absolute time lost. Wrong answers,
timeouts and worker failures give a nonzero exit status. Use `--timeout-ms`
and `--memory-mib` to set per-process time and address space limits.
