set shell := ["bash", "-euo", "pipefail", "-c"]
set positional-arguments

# The crates that build without Python, ISL or CUDA.
crates := "--workspace --exclude icosa-python --exclude icosa-isl-tree"
# Optimized builds that only compare answers. Shipped wheels and timed benchmarks keep the full release profile.
quick := "env CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16 CARGO_PROFILE_RELEASE_LTO=off"
maturin := "maturin@1.17.0"
islpy := env("ISLPY_PYTHON", "uv run --quiet --no-project --python 3.13 --with islpy==2026.2.2 python")

# List available recipes.
help:
    @just --list
# Install the pinned toolchain, developer tools and Git hooks.
install: tools hooks

# Install the Rust toolchain and user-level check tools.
tools:
    rustup toolchain install
    cargo install --locked --quiet cargo-nextest cargo-deny@0.22.3 cargo-machete@0.10.1 typos-cli@1.53.0 deslop-please@0.3.0 prek@0.6.2

# Install pre-commit and commit-msg hooks.
hooks:
    prek install -f

# Print release notes since the previous stable tag.
notes:
    #!/usr/bin/env bash
    set -euo pipefail
    mode=--unreleased
    pattern='^v[0-9]+\.[0-9]+\.[0-9]+$'
    if tag=$(git describe --tags --exact-match --match 'v[0-9]*' HEAD 2>/dev/null); then
        mode=--current
        if [[ "$tag" == *-* ]]; then pattern='^v[0-9]'; fi
    fi
    exec uvx git-cliff@2.14.2 --no-exec --offline --tag-pattern "$pattern" "$mode"

# Format every crate of the workspace.
fmt:
    cargo fmt --all

# Check Rust formatting.
fmt-check:
    cargo fmt --all --check

# Run Clippy on every Rust crate but the Python bindings. `CXX=true` skips the C++ helper of the ISL adapter.
lint:
    CXX=true cargo clippy --workspace --exclude icosa-python --all-targets --locked -- -D warnings

# Check for unused dependencies.
deadcode:
    cargo machete

# Review module structure.
deslop:
    deslop-please --allow .config/deslop.allow

# Check advisories, licences and dependency sources.
deny:
    cargo deny --workspace check

# Check spelling.
typos:
    typos

# Exercise the public API, the renderer, the C and CUDA backends and the documentation.
test:
    cargo nextest run {{crates}} --all-targets --locked
    cargo test {{crates}} --doc --locked

# Check the library without Rayon.
serial:
    cargo clippy -p icosa -p icosa-planning --no-default-features --all-targets --locked -- -D warnings
    cargo nextest run -p icosa -p icosa-planning --no-default-features --all-targets --locked

# Check the ISL schedule tree adapter. It needs a C++17 compiler and the ISL headers.
adapter-test:
    cargo test -p icosa-isl-tree --locked

# Run the emitted CUDA kernels. It needs nvcc and a CUDA device.
cuda-test:
    ICOSA_NVCC=nvcc cargo test -p icosa-cuda --locked

# Compile the emitted CUDA kernels to PTX. It needs uv, but no device.
cuda-compile:
    for body in range map; do \
        cargo run --quiet --locked -p icosa-cuda --example emit -- $body | \
            uv run --no-project --with nvidia-cuda-nvrtc-cu12 python -B backends/cuda/nvrtc.py || exit 1; \
    done

# Run an example.
run *args:
    cargo run --locked --example pipeline -- "$@"

# Count and schedule an interval recurrence, or print generated Rust with --rust.
demo size="8":
    @cargo run --quiet --locked --example wavefront -- {{quote(size)}}

# Check the RNN schedules and export a self-contained viewer. Try just rnn --weight 2.
rnn *args: python-wheel
    @OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 uv run --no-project --python 3.13 --with target/python/shared/*.whl --with numpy==2.5.5 python -B examples/rnn/demo.py "$@"

# Check the RNN viewer and animation after just rnn. Add --write to refresh the README.
rnn-preview *args:
    @uv run --no-project --python 3.13 --with playwright==1.66.1 python -B tools/rnn_preview.py "$@"

# Compare the two-batch schedules under a memory cap in bytes.
batches cap="15":
    @python3 -B tools/batches.py {{quote(cap)}}

# Solve a .poly problem or repeat a saved solve. Use --help for options.
replay +args:
    @cargo run --quiet --locked -p icosa-planning --bin icosa-replay -- "$@"

# Run all Git hooks.
prek:
    prek run --all-files

# The checks to run before every commit, and the first CI job. It needs the tools of `just install`.
verify: fmt-check lint test deadcode deslop deny typos docs

# The CI job that tests the serial build and the backup counting method.
ci-variants: serial diagnostics

# The CI job that needs uv, clang++, ISL with its headers and LLVM.
# The ISL adapter and the CUDA backend share one build of the library.
ci-native: (differential "--cases" "128") bench-check adapter-test cuda-compile

# The CI job that needs uv and clang++.
ci-python: python-test (differential-relations "--cases" "8" "--seed" "310") (scans "--runs" "1") lowering

# The CI job that needs uv, rustc and Chrome.
ci-course: rnn rnn-preview course-test

# The CI job that builds the browser wheel and exports the course.
ci-web:
    {{quick}} just course-web

# Check links, headings and private paths in the documentation, then the links of the API reference.
docs:
    python3 -B tools/check_docs.py
    RUSTDOCFLAGS="-D warnings" cargo doc -p icosa -p icosa-planning -p icosa-plot --no-deps --locked

# Force the backup counting method and compare it with a slower reference.
diagnostics $RUSTFLAGS="--cfg icosa_diagnostics" $CARGO_TARGET_DIR="target/diagnostics":
    cargo clippy -p icosa --all-targets --locked -- -D warnings
    cargo nextest run -p icosa --locked --test relations counts::

# Build the release workers for Icosa and the named engines, such as isl and mlir.
bench-build *engines:
    bash tools/bench/build.sh time "$@"

# Compare engines. For example, just bench --ops schedule --sizes 16 64 256
bench *args:
    python3 -B tools/bench/run.py --build time "$@"

# Run every benchmark operation once and check its answer.
bench-check:
    {{quick}} python3 -B tools/bench/run.py --build time --check --output target/bench/check.jsonl

# Count allocations and solver work in a separate build, so that counting never affects timings.
allocations *args:
    python3 -B tools/bench/run.py --build allocations --runs 1 --batch 1 --output target/bench/allocations.jsonl "$@"

# Write the generated loops that `scans`, `lowering` and `footprint` measure.
scan-programs:
    {{quick}} cargo run --quiet --locked --release --example scan_programs -- target/scans

# Compare compiled scans of the same schedules with those of ISL.
scans *args: scan-programs
    {{islpy}} -B tools/bench/scans.py "$@"

# Count the visits and tests of generated loops, or compare them with --baseline.
lowering *args: scan-programs
    python3 -B tools/bench/lowering.py "$@"

# Measure the size of values, of a wide union and of compiled loops.
footprint *args: scan-programs
    python3 -B tools/bench/footprint.py "$@"

# Compare randomized relation operations and exact closures with ISL.
differential-relations *args:
    {{quick}} cargo build --locked --release --example parity --target-dir target
    {{islpy}} -B tools/bench/relations.py "$@"

# Check linear systems and modular domains against enumeration, ISL and MLIR.
differential *args:
    {{quick}} bash tools/bench/build.sh time isl mlir
    python3 -B tools/bench/differential.py "$@"

# Compare the test corpus of ISL. Optional --captures accepts saved problem files.
parity *args:
    [[ -d references/isl ]] || git clone --quiet --depth 1 --branch isl-0.28 https://repo.or.cz/isl.git references/isl
    {{quick}} cargo build --locked --release --example parity --target-dir target
    {{islpy}} -B tools/bench/parity.py "$@"

# Build the wheel that the RNN demo and the course share.
python-wheel:
    rm -rf target/python/shared
    uv venv --quiet --clear --force --python 3.13 target/python/shared-venv
    {{quick}} CARGO_TARGET_DIR="$PWD/target/python" uvx {{maturin}} build -m python/Cargo.toml --release --locked -i "$PWD/target/python/shared-venv/bin/python" -o target/python/shared

# Install the local wheel and notebook runtime in a separate environment.
course-setup: python-wheel
    uv venv --clear --force --python 3.13 target/course/venv
    uv pip install --python target/course/venv/bin/python target/python/shared/*.whl marimo==0.26.1 beautifulsoup4==4.14.3 html5lib==1.1

# Build the Pyodide extension with the Emscripten SDK for marimo's runtime.
course-wheel:
    #!/usr/bin/env bash
    set -eo pipefail
    rustup target add wasm32-unknown-emscripten
    pyodide=(uvx -q --python 3.14 --from pyodide-build==0.39.4 pyodide)
    "${pyodide[@]}" xbuildenv install 314.0.0
    "${pyodide[@]}" xbuildenv install-emscripten
    sdk=$("${pyodide[@]}" config get emsdk_dir)
    export EMSDK_QUIET=1
    source "$sdk/emsdk_env.sh"
    export PYODIDE_ABI_VERSION=2026_0 PYEMSCRIPTEN_PLATFORM_VERSION=2026_0
    export RUSTFLAGS="-C link-arg=-sSIDE_MODULE=2 -C link-arg=-sWASM_BIGINT"
    export CARGO_TARGET_DIR="$PWD/target/wasm"
    uvx {{maturin}} build --locked --release --target wasm32-unknown-emscripten -i python3.14 -m python/Cargo.toml -o target/course/wheels

# Export the notebooks with shared marimo assets and one browser wheel.
course-web: course-setup course-wheel
    PYTHONPATH=course target/course/venv/bin/python -B tools/export_course.py

# Open copies of the notebooks in the editor and keep earlier changes to them.
# Delete target/course/work to start again.
course *args:
    #!/usr/bin/env bash
    set -euo pipefail
    test -x target/course/venv/bin/marimo || just course-setup
    mkdir -p target/course/work
    cp course/lesson.py target/course/work/
    for file in course/[0-9][0-9]_*.py; do
        test -e "target/course/work/${file##*/}" || cp "$file" target/course/work/
    done
    cd target/course/work && ../venv/bin/marimo edit . "$@"

# Run the notebooks, exercises and programs, and check their results.
course-test: course-setup
    cd course && ../target/course/venv/bin/marimo check --strict [0-9][0-9]_*.py
    target/course/venv/bin/python -B course/test_notebooks.py

# Build, install and test a wheel. Then compare its plans and rankings with exhaustive search.
python-test:
    #!/usr/bin/env bash
    set -euo pipefail
    export CARGO_TARGET_DIR="$PWD/target/python"
    cargo clippy -p icosa-python --locked -- --no-deps -D warnings
    uv venv --clear --force "$CARGO_TARGET_DIR/venv"
    interpreter="$CARGO_TARGET_DIR/venv/bin/python"
    wheels=$(mktemp -d "$CARGO_TARGET_DIR/wheels.XXXXXX")
    {{quick}} uvx {{maturin}} build -m python/Cargo.toml --release --locked -i "$interpreter" -o "$wheels"
    uv pip install --no-index --reinstall --python "$interpreter" "$wheels"/*.whl
    uv pip install --python "$interpreter" islpy==2026.2.2
    "$interpreter" -B -m unittest discover -v -s python/tests
    "$interpreter" -B -m unittest discover -v -s tools/bench
    "$interpreter" -B tools/memory.py
    "$interpreter" -B tools/bench/objectives.py --repeat 1
    "$interpreter" -B tools/bench/objectives.py --search 4

# Run against an islpy interpreter with Barvinok. Install only into target/.
counting *args:
    #!/usr/bin/env bash
    set -euo pipefail
    export CARGO_TARGET_DIR="$PWD/target/python"
    interpreter="${ISLPY_PYTHON:-python3}"
    mkdir -p "$CARGO_TARGET_DIR"
    tmp=$(mktemp -d "$CARGO_TARGET_DIR/counts.XXXXXX")
    uvx {{maturin}} build -m python/Cargo.toml --release --locked -i "$interpreter" -o "$tmp"
    uv pip install --no-index --python "$interpreter" --target "$tmp/lib" "$tmp"/*.whl
    PYTHONPATH="$tmp/lib${PYTHONPATH:+:$PYTHONPATH}" "$interpreter" -B tools/bench/counting.py "$@"
