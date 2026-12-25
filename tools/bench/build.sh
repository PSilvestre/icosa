#!/usr/bin/env bash
# Usage: build.sh time|allocations [isl] [mlir]. Always build the Icosa worker.
set -euo pipefail
build=$1
shift
flags=(-O3 -DNDEBUG)
cxx=${CXX:-clang++}
if [[ $build == allocations ]]; then
    out=target/instrumented
    RUSTFLAGS="${RUSTFLAGS:-} --cfg icosa_allocations" \
        cargo build --locked --release --example measure --target-dir "$out"
    if (($#)); then
        if pkg-config --exists libtcmalloc_minimal; then
            read -ra tcmalloc < <(pkg-config --cflags --libs libtcmalloc_minimal)
            flags+=(-DALLOCATION_METRICS "${tcmalloc[@]}")
        else
            echo "Install gperftools for native allocation counts. Only Rust counts are available." >&2
        fi
    fi
else
    out=target/bench
    cargo build --locked --release --example measure --target-dir target
fi
mkdir -p "$out"

build_isl() {
    "$cxx" -std=c++17 tools/bench/isl.cpp "${flags[@]}" $(pkg-config --cflags --libs isl) -o "$out/isl"
}

build_mlir() {
    if [[ ! -d references/fpl ]]; then
        git clone --filter=blob:none --no-checkout --depth 1 --branch "llvmorg-$(llvm-config --version)" \
            https://github.com/llvm/llvm-project.git references/fpl
        git -C references/fpl sparse-checkout set --no-cone /mlir/include/mlir/Analysis/Presburger/ \
            /mlir/lib/Analysis/Presburger/ /mlir/unittests/Analysis/Presburger/ /LICENSE.TXT
        git -C references/fpl checkout
    fi
    export root=$PWD/references/fpl/mlir cxx
    objects="target/bench/$(git -C references/fpl rev-parse --short HEAD)-$(llvm-config --version)"
    mkdir -p "$objects"
    (
        cd "$objects"
        find "$root/lib/Analysis/Presburger" -name '*.cpp' -print0 |
            xargs -0 -P 4 -n 1 bash -c '
            obj=$(basename "$1" .cpp).o
            if [[ ! -e "$obj" || "$1" -nt "$obj" ]]; then
                "$cxx" $(llvm-config --cxxflags) -O3 -DNDEBUG -I"$root/include" -c "$1" -o "$obj"
            fi' _
    )
    "$cxx" $(llvm-config --cxxflags) -I"$root/include" tools/bench/mlir.cpp "$objects"/*.o \
        "${flags[@]}" $(llvm-config --ldflags --libs support --system-libs) -o "$out/mlir"
}

for engine; do "build_$engine"; done
