<h1 align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="docs/logo-dark.svg">
    <img src="docs/logo.svg" width="285" alt="Icosa">
  </picture>
</h1>

<p align="center"><strong>Exact integer relations and polyhedral scheduling in Rust.</strong></p>
<p align="center">
  <a href="#quick-start">Rust</a> · <a href="python/README.md">Python</a> ·
  <a href="https://pedrosilvestre.com/projects/icosa/guide/">Course</a> · <a href="docs/plotting.md">Plotting</a> · <a href="docs/scheduling.md">Scheduling</a> · <a href="docs/algebra.md">Algebra</a> ·
  <a href="https://github.com/greenlionlabs/icosa/releases">Releases</a>
</p>

Icosa is a Rust library for reasoning about loops. Describe each iteration
as an integer point and each dependency as a relation between points.
Icosa can count the iterations, find and check an execution order, identify
parallel loops and generate Rust. Optional backends emit
[C loops](backends/c) and [CUDA kernels](backends/cuda) for selected operations.
Icosa needs no external solver.

**One network, different schedules.** Running layer B sooner frees layer A’s
states earlier. Each switch reloads weights. Change the
[objective](docs/objectives.md#schedule-a-two-layer-rnn) and Icosa picks a
different order for the same computation.

<p align="center">
  <a href="examples/rnn/demo.py"><picture>
    <source media="(prefers-reduced-motion: reduce)" srcset="docs/rnn.png">
    <img src="docs/rnn.webp" width="844" alt="All 132 schedules produce identical outputs. Pairs minimise peak state, one layer switch minimises weight loads, and groups of three minimise the sum of peak state and bytes copied.">
  </picture></a>
</p>

Run `just rnn` with [just](https://just.systems) and [uv](https://docs.astral.sh/uv/)
to reproduce the demo and explore the schedules locally.
The [Python example](examples/rnn/demo.py) checks every output byte for byte
with NumPy. Results use Icosa 0.22.2 (commit `9bb604e`) on 2026-12-25.

## Quick start

Icosa is experimental. Pin a [release](https://github.com/greenlionlabs/icosa/releases)
in `Cargo.toml`, or [install the Python bindings](python/README.md). Try the
[interactive tour](python/tour.ipynb) with the development wheel.
The examples on this page match this checkout. For the guides of a
release, open the repository at its tag.

```toml
[dependencies]
icosa = { git = "https://github.com/greenlionlabs/icosa", tag = "v0.24.0" }
```

Icosa needs Rust 1.100 or later. Choose an example below, save it as
`src/main.rs` and run `cargo run`. For the API reference, run
`cargo doc --open -p icosa` in your project.

### Find the inputs a computation reads

Eight iterations read from a three-element buffer. Which elements do the
first two iterations need? Here each arrow points from an iteration to the
element it reads.

```rust
use icosa::{Relation, Set, Values};

fn main() -> icosa::Result<()> {
    let reads: Relation = "{ C[i] -> P[i % 3] : 0 <= i < 8 }".parse()?;
    let first_two: Set = "{ C[0]; C[1] }".parse()?;
    let needed = reads.image(&first_two)?;
    assert!(needed.is_equal(&"{ P[0]; P[1] }".parse()?)?);
    assert_eq!(reads.range()?.count(&Values::new())?, 3.into());
    Ok(())
}
```

`image` follows arrows from the selected points. `range` collects targets
from all eight iterations. Each distinct target counts once.

### Find a parallel execution order

<p align="center">
  <a href="docs/demo.mp4"><picture>
    <source media="(max-width: 600px)" srcset="docs/demo-compact.png">
    <source media="(prefers-reduced-motion: reduce)" srcset="docs/demo.png">
    <img src="docs/demo.webp" width="800" alt="Each dot is one loop iteration. Mapping (i, j) to step j minus i groups 36 iterations into eight waves.">
  </picture></a><br>
  <sub><a href="docs/demo.mp4">Watch (7:01)</a> · <a href="docs/slides.pdf">Slides</a> · <a href="docs/demo.index.txt">Transcript</a> · <a href="docs/demo.srt">Captions</a> · <a href="examples/wavefront.poly">Input</a> · <a href="examples/wavefront.rs">Rust example</a><br>The timings in the video are from Icosa v0.8.</sub>
</p>

**Which iterations can run together?** Each dot represents one loop iteration.
Suppose `S[i, j]` stores the largest value from position `i` through `j`.
To compute `S[2, 5]`, take the larger of `S[3, 5]` and `S[2, 4]`. Each read
comes from the previous wave, so all iterations on the gold diagonal can
run in parallel.

Run the [wavefront example](examples/wavefront.rs) from the repository root with [just](https://just.systems).

```sh
just demo 8         # Show which intervals can run together
just demo 1000000   # Count 500,000,500,000 intervals without listing them
just demo --rust    # Print the generated loop nest
```

Without just, run `cargo run --locked --example wavefront -- 8`.

You can also [derive the arrows from reads and writes](docs/accesses.md).

In the Rust example, dependencies point from earlier to later. The last
rule asks Icosa to align intervals of equal length.

```rust
use icosa::{Problem, Solver};

fn main() -> icosa::Result<()> {
    let problem: Problem = "
        domain = [N] -> { S[i,j] : 0 <= i <= j < N }
        left   = { S[i+1,j] -> S[i,j] }
        right  = { S[i,j-1] -> S[i,j] }
        wave   = { S[i,j] ~! S[i+1,j+1] }
    ".parse()?;

    let schedule = problem.solve(&Solver::default())?;
    assert!(schedule.is_parallel(1)?);
    print!("{}", schedule.rust()?);
    Ok(())
}
```

Icosa finds `t = j − i` and checks the dependencies for every `N`.
The generated loops visit waves in order. Levels count from the outermost
loop, so `is_parallel(0)` asks about the waves and `is_parallel(1)` about the
iterations inside one wave. A backend can distribute the latter.

## Guides

| Task | Start here |
|---|---|
| Build and query sets or relations | [Algebra](docs/algebra.md) · [Typed builder](docs/algebra.md#build-the-same-query-without-strings) · [Python](python/README.md#query-a-set) |
| Count, compare or simplify | [Counts and bounds](docs/algebra.md#counts-and-bounds) · [What counting costs](docs/counting.md) · [Queries](docs/algebra.md#queries-on-sets-and-relations) |
| Order iterations and generate loops | [Scheduling](docs/scheduling.md) · [Solver choices](docs/scheduling.md#choose-a-solver) · [Edits](docs/scheduling.md#edit-a-schedule) · [Lowering](docs/scheduling.md#generate-rust-loops) |
| Diagnose an unexpected result | [Order failures](docs/scheduling.md#explain-an-order-or-change-a-placement) · [Save and replay](docs/replay.md) |
| Limit, time out or cancel work | [Rust requests](docs/scheduling.md#limit-one-request) · [Python requests](python/README.md#request-controls) |
| Restrict execution to the required points | [Demand and safe domains](docs/algebra.md#required-points-and-safe-domains) · [Runtime bounds](docs/dynamic-execution.md) |
| Optimize schedules or plan storage | [Objectives](docs/objectives.md) · [Memory](docs/memory.md) · [Fixed layouts](docs/retention.md) |
| Verify a layout or buffer donation | [Cell reuse](docs/storage-proofs.md#reuse-under-an-accepted-order) · [Donation](docs/storage-proofs.md#prepared-donations) |
| Evaluate Icosa | [Design](docs/design.md) · [Benchmarks](docs/benchmarks.md) · [ISL and Pluto comparison](docs/parity.md) · [Changelog](CHANGELOG.md) |

From the repository root, run `just verify` for the Rust checks and
`just python-test` to build and test a wheel. Run `just` to list all recipes.

## License

Use Icosa under the [MIT license](LICENSE-MIT) or the
[Apache License 2.0](LICENSE-APACHE), at your choice.

Unless you state otherwise, any contribution you submit for inclusion in
Icosa, as defined in the Apache-2.0 license, is licensed under both, without
any additional terms or conditions.
