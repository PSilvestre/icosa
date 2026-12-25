#!/usr/bin/env bash
set -euo pipefail
mkdir -p target/bench
out=target/bench
flags=()
if [[ ${1:-} == allocations ]]; then
    out=target/instrumented
    cargo build --locked --release --example measure --example compare --features allocation-metrics --target-dir "$out"
    if [[ ${2:-all} == rust ]]; then exit 0; fi
    if pkg-config --exists libtcmalloc_minimal; then
        flags=(-DALLOCATION_METRICS $(pkg-config --cflags --libs libtcmalloc_minimal))
    else
        echo "Install gperftools for native allocation counts. Only Rust counts are available." >&2
    fi
else
    cargo build --locked --release --example measure
    if [[ ${2:-all} == rust ]]; then exit 0; fi
fi
if [[ ! -d references/fpl ]]; then
    git clone --filter=blob:none --no-checkout --depth 1 --branch "llvmorg-$(llvm-config --version)" \
        https://github.com/llvm/llvm-project.git references/fpl
    git -C references/fpl sparse-checkout set --no-cone /mlir/include/mlir/Analysis/Presburger/ \
        /mlir/lib/Analysis/Presburger/ /mlir/unittests/Analysis/Presburger/ /LICENSE.TXT
    git -C references/fpl checkout
fi
cxx=${CXX:-clang++}
root=$PWD/references/fpl/mlir
objects="target/bench/$(git -C references/fpl rev-parse --short HEAD)-$(llvm-config --version)"
mkdir -p "$objects"
export root cxx
(
    cd "$objects"
    find "$root/lib/Analysis/Presburger" -name '*.cpp' -print0 |
        xargs -0 -P 4 -n 1 bash -c '
        obj=$(basename "$1" .cpp).o
        if [[ ! -e "$obj" || "$1" -nt "$obj" ]]; then
            "$cxx" $(llvm-config --cxxflags) -O3 -DNDEBUG -I"$root/include" -c "$1" -o "$obj"
        fi' _
)
"$cxx" $(llvm-config --cxxflags) -O3 -DNDEBUG -I"$root/include" tools/bench/native.cpp "$objects"/*.o \
    "${flags[@]}" $(llvm-config --ldflags --libs support --system-libs) $(pkg-config --libs --cflags isl) -o "$out/native"
