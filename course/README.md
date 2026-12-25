# Polyhedral Compilation with Icosa

Each chapter of the book is a runnable [marimo](https://marimo.io/) notebook. Start with a
loop over pixels, then use the same integer points to reason about order,
storage and communication. Basic Python is enough for the first lesson.

From the repository root, with [uv](https://docs.astral.sh/uv/), [just](https://just.systems/)
and the repository Rust toolchain installed, run

```sh
just course
```

Open **00_start.py** for the course contents. The first launch builds the
local Python wheel and installs marimo under `target/course/`. Run
`just course-setup` to refresh it after changing the bindings. The lessons
run locally on a CPU. No GPU, cluster or external solver is needed.

Predict an outcome before moving the slider or checkbox. Press Play in
an animated grid or drag the time slider to inspect a step. Click a point
in a linked plot to follow it across panels. Press Escape to clear it. Every
exercise gives a hint after an incorrect answer and explains a correct one.
When a worked example follows the quiz, compare the cases and predict what
changes on a new input. The example uses its own settings. The reading edition
includes the same figures and prints the solutions beside the questions.

## Run in a browser

Install the `wasm32-unknown-emscripten` target with rustup. Run
`just course-web` from the repository root. It sets up the Pyodide
cross-build environment, builds one wheel and exports the contents and
all lessons to `target/course/web/`. Serve that directory over HTTP,
for example with `python3 -m http.server --bind 127.0.0.1 --directory target/course/web`.

The browser runs the Python cells with Pyodide. It needs network access
to load the runtime and packages. All diagrams use SVG. The export
contains the notebook source and compiled package.

Each notebook supplies the prose, figures, displayed code and quiz for
both editions. The exporter runs the notebook at its initial settings,
checks the quiz with the correct answer and writes a reading copy to
`book.json`. The website renders this copy without a Python runtime.
Follow a link beside a setting to run that chapter in marimo.

The [exercises](book/) extend each chapter with a program and a worked
answer. The playground runs each program in a fresh Python
namespace with `import icosa as ic`, `show`, `show_tree`, `show_order` and
`compare` supplied by [playground.py](playground.py). The shared examples
in [models.py](models.py) are packaged with the helpers in `classroom.zip`.

## Reading paths

The book and the notebooks follow the same order. Numbers identify the
notebook files so saved links keep working as the course grows.

| Exercises | Notebook files |
|---|---|
| [I · From a loop to a model](book/01-loops.md) | [01](01_sites.py), [37](37_meaning.py) |
| [II · Sets and relational algebra](book/02-algebra.md) | [38](38_spaces.py), [02](02_strides.py), [03](03_relations.py), [39](39_functions.py), [40](40_composition.py), [41](41_products.py), [64](64_powers.py) |
| [III · Presburger arithmetic](book/03-presburger.md) | [42](42_formulas.py), [43](43_projection.py), [44](44_universal.py), [45](45_division.py), [65](65_constraints.py), [68](68_fibers.py), [46](46_extrema.py), [47](47_context.py), [48](48_hulls.py), [66](66_affine.py), [67](67_vertices.py) |
| [IV · Symbolic functions and counting](book/04-functions.md) | [49](49_quasi.py), [50](50_pieces.py), [51](51_pullback.py), [04](04_counting.py), [52](52_periods.py), [69](69_guarded.py), [70](70_folds.py) |
| [V · Extracting the program model](book/05-model.md) | [53](53_extraction.py), [05](05_accesses.py), [54](54_aliases.py), [55](55_tags.py), [35](35_guards.py) |
| [VI · Dependence and dataflow analysis](book/06-flow.md) | [06](06_dependences.py), [07](07_order.py), [56](56_optional.py), [57](57_kills.py), [58](58_boundary.py), [59](59_ambiguity.py), [71](71_dense.py) |
| [VII · Scheduling and certificates](book/07-scheduling.md) | [08](08_schedules.py), [09](09_transform.py), [10](10_tiles.py), [11](11_fusion.py), [12](12_trees.py), [13](13_farkas.py), [60](60_coordinates.py), [14](14_solvers.py), [15](15_waves.py), [72](72_rewrites.py), [73](73_bands.py), [74](74_expansion.py), [75](75_extension.py) |
| [VIII · Diagnosing and repairing schedules](book/08-evidence.md) | [22](22_conflicts.py), [31](31_search.py), [32](32_parameters.py) |
| [IX · Memory and optimization](book/09-memory.md) | [16](16_demand.py), [17](17_precision.py), [18](18_memory.py), [19](19_reuse.py), [36](36_storage.py), [20](20_objectives.py), [21](21_frontier.py), [33](33_budget.py), [34](34_improve.py) |
| [X · Code generation and execution](book/10-execution.md) | [23](23_rust.py), [76](76_scans.py), [24](24_c.py), [25](25_cuda.py), [26](26_layouts.py), [27](27_shards.py), [28](28_events.py), [29](29_footprints.py), [30](30_recomputation.py) |
| [XI · Complete programs](book/11-programs.md) | [61](61_ranges.py), [62](62_streaming.py), [63](63_distributed.py) |

To explore the Icosa APIs, follow three questions.

- Which points survive the model? Inspect [constraints](65_constraints.py),
  [affine hulls](66_affine.py), [vertices](67_vertices.py) and [strides](68_fibers.py).
- How much work follows from a choice? Trace [path lengths](64_powers.py)
  and [dense dataflow](71_dense.py), then compare [guarded costs](69_guarded.py)
  with [pointwise minima](70_folds.py).
- Which changes preserve a program? Edit [groups](72_rewrites.py) and
  [bands](73_bands.py), [replicate reads](74_expansion.py),
  [insert work](75_extension.py) and inspect the [loop tree](76_scans.py).

For schedules imported from ISL, the [Rust adapter](../adapters/isl-tree/README.md)
checks nested expansions and extensions. The Python notebooks build
the corresponding schedules directly.

For a shorter tour, try **01 → 03 → 08 → 13 → 15 → 18 → 28**.
For scheduling, follow [Farkas’ lemma](13_farkas.py) into
[Pluto and Feautrier](14_solvers.py) and [wavefronts](15_waves.py).
The storage sequence **11 → 18 → 19 → 21 → 28** follows the photo pipeline.
Try **03 → 10 → 16 → 29 → 30** to follow a filter from reads to recomputation.

## Edit and extend

Edit the explanation and its computation in the notebook. Use
`page.read` with Markdown links to sibling Python files to connect
chapters. Keep follow-up problems in the corresponding part of
`book/`. The exporter matches their headings to the notebook numbers.

Open the directory in the editor after setup, then choose a chapter.
Run both commands from the repository root.

```sh
(cd course && ../target/course/venv/bin/marimo edit .)
just course-test
```

Try three experiments after the guided exercises.

1. In [05](05_accesses.py), enlarge the allocation by one location. Change
   the independent Python bounds check too. Which positive shift now fits?
2. In [18](18_memory.py), change `photo_mib` to 256 and find the largest queue depth that fits in 512 MiB.
3. In [28](28_events.py), replace four photos with six. Predict both
   makespans, then update the domain, guarantee and assertions to check them.

The tests run each book example, check the reading order and exercise
every notebook control setting and both feedback paths. They
compile the generated Rust and C with `rustc` and `cc`, then use `c++`
to simulate the CUDA lanes. Notebook 23 calls Icosa's Rust emitter. Notebooks
24 and 25 construct deliberately small emitters in Python. For a native
implementation see the [Rust CUDA backend](../backends/cuda). Notebooks 26–28 model
hardware with relations and scheduling rules.
The costs are predictions under the stated assumptions.

The sequence draws inspiration from [Hands-on Polyhedral](https://github.com/PSilvestre/polyhedral-model-tutorials).
Examples and exercises are written for Icosa. See also the
[Python guide](../python/README.md) and [plotting reference](../docs/plotting.md).
