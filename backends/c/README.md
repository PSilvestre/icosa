# C loop generation

Call `icosa_c::emit(&nodes, &Options::default())?` with the nodes of [`Schedule::lower`](../../docs/scheduling.md#generate-rust-loops).
The result is a standalone C11 function for GCC or Clang. It uses their
checked arithmetic builtins. No Rust runtime or Icosa library is required at execution.

From the repository root, run

```sh
export CARGO_TARGET_DIR="$PWD/target"
cargo run --locked -p icosa-c --example emit > target/scan.c
cc -std=c11 -O2 -c target/scan.c -o target/scan.o
cargo test --locked -p icosa-c
```

```c
int icosa_run(void *ctx, int (*lookup)(void *, const char *, int64_t *),
              void (*emit)(void *, const char *, const int64_t *, size_t));
```

`Options::name` replaces `icosa_run`, so that several scans link into one program.
Compile each scan as its own translation unit.

The caller supplies both callbacks. For each referenced parameter, `lookup`
writes its value and returns nonzero on success. Each `emit` receives the
statement name, original coordinates and arity. The coordinates live only
during the call. A scalar has arity zero and a null coordinate pointer.

Generation rejects constants outside `int64_t` and names containing a null
byte. Execution returns 0 on success, 1 for a missing parameter and 2 for
arithmetic overflow. An error comes before the first `emit`.

`LoopNode::parameter_limit` proves a range of parameters without overflow.
There the scan uses plain loops and arithmetic. Outside it the scan checks
each operation and runs twice: once to look for an overflow, then with calls.
It can report an overflow in an intermediate sum although all coordinates fit.

For threads, call `schedule.mark_parallel(&mut nodes)?` and set
`Options::openmp`. The outermost proved loop of each nest then gets
`#pragma omp parallel for`, so `emit` must allow concurrent calls. Compile with
`-fopenmp`. A loop over several ranges, or outside the proved parameters, stays
serial.

The [tests](tests/traces.rs) compare compiled traces against checked plans
with undefined behavior sanitization enabled.
