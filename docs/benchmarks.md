# Benchmarks

This page has no results. Run the [commands below](#reproduce) on one idle
machine and state the revision, the date and the host with every number you
publish. `just bench` writes them to its JSON lines.

Measure schedule construction separately from the execution of generated
loops. The former times the scheduler, while the latter measures the code
that visits each iteration.

## Which tool answers which question

| Question | Command |
|---|---|
| How fast are set operations and schedules, next to ISL and MLIR? | `just bench` |
| How many allocations, pivots and cuts does one operation need? | `just allocations` |
| How fast do generated loops run, next to loops from ISL? | `just scans` |
| How many visits and tests do generated loops make? | `just lowering` |
| How large are values, wide unions and compiled loops? | `just footprint` |
| Which schedule leaves more parallelism and shorter waits? | `tools/bench/orders.py` |
| How good and how fast is a [saved solve](replay.md)? | `tools/bench/quality.py` |
| How much work does a tie order or a statement name cost? | `tools/bench/ordering.py` |
| How close do ranking and guided search come to the optimum? | `tools/bench/objectives.py` |
| How does counting scale? | `tools/bench/count_scale.py` |
| How do Python queries compare with islpy and Barvinok? | `just counting` |
| Do equivalent inputs cost the same? | `tools/bench/invariance.py` |
| How do access analysis and edits scale? | `tools/bench/schedule_scale.py` |
| What do Python calls and batches cost? | `tools/bench/binding.py`, `tools/bench/python_api.py` |
| When does a prepared comparison pay off? | `cargo run --release --locked --example compare_queries` |
| When do more workers help? | `cargo run --release --locked --example batches` |

## Read the results

- **Profile.** Cargo ignores the release profile of a dependency. An
  application gets the speed of these builds only if it also sets
  `lto = "thin"` and `codegen-units = 1`. Recipes that only check answers use
  16 units. Build a wheel with `uvx maturin build --release` before you time
  Python calls.
- **First queries.** ISL keeps some answers on a set and Icosa keeps none.
  `empty` and `sample` therefore give each ISL call a set of its own.
- **Shapes.** `schedule`, `star`, `fanout`, `tiles` and `cycle` have one loop
  per statement and few distinct relations. Icosa shares proofs between equal
  relations, so these cases favour it. Add `grid` for two loops per statement
  and `tools/bench/quality.py` for problems from a real program. The
  `pieces-` operations use overlapping unions.
- **Workers.** More workers help operations on unions with many tuple spaces.
  Schedule construction gains little. Set `RAYON_NUM_THREADS=1` to compare
  with ISL, which uses one thread.

## Schedule quality

Use `tools/bench/orders.py` to compare two-stage pipelines. Each value
produced by `A[i]` must be available before `B[i]` runs. Compare which
axis can run in parallel and how many values wait for their consumer.

## Counting

Use `tools/bench/count_scale.py` to time counting across input sizes.
Run the same cases with `--barvinok` for comparison. Record timeouts
separately from completed measurements.

## Reproduce

The comparison with ISL needs Python 3, a C++ compiler and ISL with its
headers. The `mlir` engine also needs LLVM with `llvm-config`. Run the Python
commands in an environment with the local Icosa wheel and islpy-barvinok.
Pin the shell to one available core with `taskset` before running the commands.

```sh
export RAYON_NUM_THREADS=1
just bench --ops schedule stencil star fanout tiles cycle grid --sizes 8 64 256 \
    --engines pluto isl --rounds 12 --runs 5 --batch 1 --timeout 45
just bench --ops empty lexmin lexfrac lexdense difference --sizes 4 16 \
    --engines icosa isl mlir --rounds 12 --runs 5 --batch 16
just bench --ops pieces-intersection pieces-difference pieces-project --sizes 4 16 64 \
    --engines icosa isl --rounds 12 --runs 5 --batch 16
just scans --runs 24
python3 -B tools/bench/orders.py
python3 -B tools/bench/count_scale.py --runs 3 --timeout-ms 15000
python3 -B tools/bench/count_scale.py --barvinok --timeout-ms 60000
```

Every worker checks its answer against a known result or an independent
library, and a wrong answer stops the run. `just bench-check` runs each
operation once.

To compare generated loops with an earlier revision, run `just scan-programs`
there, copy `target/scans` and pass the copy as `--baseline` to `just scans`
or `just lowering`.

## Equivalent inputs

Run on Linux. Pin the driver to one available core for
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
