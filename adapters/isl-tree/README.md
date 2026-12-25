# ISL schedule trees

This optional crate uses a C++17 compiler and the system ISL headers and
library. It runs its ISL helper from Cargo's build directory. Keep that
directory available when calling the adapter. Run from the repository root.

```sh
cargo test --locked -p icosa-isl-tree
cargo nextest run --locked --test oracles
cargo build --release --locked --example flow_scale
python3 -B tools/bench/schedule_scale.py --rounds 9 >target/schedule-scale.jsonl
```

- `canonical` reads and writes native ISL syntax and checks ISL structural
  equality after reparsing. It preserves guards, contexts, expansions and
  extensions. Those nodes need prefix or effect proofs for execution, so
  `import` rejects them explicitly.
- `import_checked(problem, text)` proves parameter contexts and guards over
  reachable prefixes. Its executable tree provides `schedule()`, `edit()` and
  `export()`. The schedule lowers using the occurrence statements.
- `import_effectful(original, text, occurrences, effects)` accepts one expansion
  or extension anywhere under the domain. First bind the original effects
  with `Schedule::bind_effects`. Supply the occurrence problem and direct effects.
  Expansion must invert the contraction and can only repeat pure reads.
  Each insertion needs a reachable band prefix and a required order.
- For multiple expansions or extensions, use
  `import_staged(original, text, intermediate, occurrences, effects)`.
  In tree traversal order, supply one `(&Schedule, &Dependences)` pair after
  each change except the last. Each pair covers the entire intermediate
  domain, including unchanged siblings. The tree gives the final schedule.
  Use the executable tree's `export()` to retain the original domain, filters
  and checked nodes. A bare schedule cannot reproduce their ISL syntax.
- `import(problem, text)` returns a `Schedule` with the same domain, checked
  against the original rules. It keeps bands, marks, sequences and sets. A child filter is intersected with its
  parent. All siblings together must form a partition. A band has one affine
  or floor expression per statement and member. Claims of coincidence and
  permutability are checked against the problem.
- `export(schedule)` preserves unordered branches and writes the levels that
  only break ties as bands. Each band states the strongest claims that hold.
  AST options are one native union set per band. Fields needing string escapes
  are unsupported.

## Evidence and limits

The adapter tests compare full flow and both missing-source relations on
strict total schedules. ISL can serialize set children in a map. Icosa keeps
those siblings unordered in schedule queries. Icosa distinguishes a killed value
from an incoming value and rejects automatic rescheduling with ambiguous
or erased reads. ISL flow lacks these separate boundary results. The native
flow comparison therefore excludes kills and ties. The Rust execution
oracle covers both, including an observer after all writes.

Each scaling sample prepares inputs, warms up, then times one operation with
fresh work counters. It reports process peak RSS on Linux (including setup),
solver workspace, work and visited directed event-space pairs. Half of the
statements write and the rest read. Sparse statements have disjoint arrays.
Each dense reader touches every writer's cell. The dense output alone grows
quadratically. Edit runs interchange two axes in every branch, either in one
batch or one checked edit per branch. The runner alternates modes and reports
medians and median absolute deviations. The per-process limits default to
120 seconds and 8 GiB. Failed samples are retained and make the runner exit
unsuccessfully.
