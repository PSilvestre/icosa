# CUDA backend

[Emit a kernel](examples/emit.rs) for an independent map or a triangular
range recurrence. Supply a concrete `S` domain, any additional hard rules,
one signed 32-bit operation and a buffer layout. No arbitrary CUDA fragments.

`Program::lower` computes the original access dependences and checks a
schedule whose one level is the launch. It leaves all lanes in one launch unordered.
One lane writes one cell. The output follows the input in the allocation.
For the triangle, a row stride of at least `n` separates rows. The tail
guard limits `i` to `[0,n-wave)`, so `j = i + wave` stays in bounds.
Both off-diagonal inputs come from the preceding launch on the same
stream. There are no block barriers or inter-block waits.
The offsets of these inputs in the kernel come from the table that the proof
reads. The base index of a cell and the diagonal case are written by hand.

Pass a device allocation of the declared length with initialized inputs
to `icosa_launch`. Keep it alive and free of conflicting accesses until
the stream completes. Check both launch and completion status. For direct
kernel use, follow `Program::launches` exactly.

From this directory, set `CARGO_TARGET_DIR` to the repository's `target/`.
`cargo test` runs the emitted C++ with simulated lanes and checks all cells,
including padding. `ICOSA_NVCC=nvcc cargo test` runs it on a CUDA device too.
To compile the kernels without a device, run from the repository root

```sh
for body in range map; do
  cargo run --locked -p icosa-cuda --example emit -- $body |
    uv run --no-project --with nvidia-cuda-nvrtc-cu12 python -B backends/cuda/nvrtc.py
done
```
