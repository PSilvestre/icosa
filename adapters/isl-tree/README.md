# ISL schedule trees

This optional crate uses a C++17 compiler and the system ISL headers and
library. It runs its ISL helper from Cargo's build directory. Keep that
directory available when calling the adapter. Run from the repository root.

```sh
cargo test --locked -p icosa-isl-tree
```

- `canonical` reads and writes native ISL syntax and checks ISL structural
  equality after reparsing. It preserves guards, contexts, expansions and
  extensions. Those nodes need prefix or effect proofs for execution, so
  `import` rejects them explicitly.
- `import_checked(problem, text)` proves parameter contexts and guards over
  reachable prefixes. Its executable tree provides `schedule()`, `edit()` and
  `export()`. The schedule lowers using the occurrence statements.
- `import_staged(original, text, intermediate, occurrences, effects)` accepts
  expansions and extensions anywhere under the domain. `original` is a
  `Bound` schedule, which holds its checked effects. Supply the occurrence problem
  and direct effects. Expansion must invert the contraction and can only repeat pure reads.
  Each insertion needs a reachable band prefix and a required order.
  In tree traversal order, `intermediate` has one `(&Schedule, &Dependences)`
  pair after each change except the last, so none for a single change. Each pair
  covers the entire intermediate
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
  At one position the conditions come before the marks. Their order in the
  imported tree is not kept and has no effect on the schedule.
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
