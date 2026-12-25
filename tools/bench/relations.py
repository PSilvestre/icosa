"""Compare exact relation operations with ISL, including cyclic finite unions."""

import argparse
import random

import islpy as isl
from parity import Worker


def affine(rng, x):
    a = rng.choice((-3, -2, -1, 1, 2, 3))
    c = rng.randint(-9, 9)
    return f"floor(({a}*{x}{c:+d})/{rng.randint(2, 9)})"


def mapping(rng, source, target):
    rows = []
    for _ in range(rng.randint(1, 3)):
        expr = affine(rng, "i")
        m = rng.randint(2, 6)
        rows.append(
            f"{source}[i] -> {target}[{expr}] : -N<=i<=N and i%{m}={rng.randrange(m)}"
        )
    return "[N] -> { " + "; ".join(rows) + " }"


def graph(rng, n):
    branches = []
    for _ in range(rng.randint(2, 5)):
        d = rng.choice((-3, -2, -1, 1, 2, 3))
        m = rng.randint(1, 4)
        branches.append(
            f"A[i]->A[j]:0<=i<{n} and 0<=j<{n} and j=i{d:+d} and i%{m}={rng.randrange(m)}"
        )
    return "{ " + "; ".join(branches) + " }"


def grid(rng):
    steps = [rng.choice((-1, 1)) for _ in range(rng.randint(2, 4))]
    names = [f"x{i}" for i in range(len(steps))]
    weights = [rng.randint(1, 4) for _ in steps]
    cost = "".join(f"{w * d:+d}*{x}" for x, w, d in zip(names, weights, steps)).lstrip(
        "+"
    )
    rows = []
    for axis, step in enumerate(steps):
        dest = names.copy()
        dest[axis] += f"{step:+d}"
        rows.append(
            f"A[{','.join(names)}]->A[{','.join(dest)}]:{cost}<=N-{weights[axis]}"
        )
    # The weighted cost strictly increases on every move. All valid
    # paths can be sorted by axis. Close each axis with ISL and compose
    # in that order, including the option to skip any subset of axes.
    paths = isl.UnionMap("[N] -> { }")
    for row in rows:
        single, exact = isl.UnionMap("[N] -> {" + row + "}").transitive_closure()
        if not exact:
            raise AssertionError(("inexact reference", row))
        paths = paths.union(single).union(paths.apply_range(single))
    return "[N] -> {" + "; ".join(rows) + "}", paths.coalesce()


def checks(rng):
    a, b = mapping(rng, "A", "B"), mapping(rng, "B", "C")
    yield "typed", a, isl.UnionMap(a)
    wrapped = f"[N]->{{ [A[i]->B[{affine(rng, 'i')}]] -> [C[i]->D[]] : i<N }}"
    yield "typed", wrapped, isl.UnionMap(wrapped)
    yield "then", a + "\t" + b, isl.UnionMap(a).apply_range(isl.UnionMap(b))
    expr = affine(rng, "i")
    value = f"[N]->{{ S[i,j,k] : -N<=i<=N and j={expr} and k={affine(rng, 'j')} }}"
    yield "set", value, isl.Set(value)
    # ISL drops the tuple name on projection. icosa preserves it.
    yield (
        "project",
        value,
        isl.Set(value).project_out(isl.dim_type.set, 0, 1).set_tuple_name("S"),
    )

    # Every positive shortest path visits at most n edges, even a cycle.
    # ISL's general transitive closure can return an overapproximation.
    n = rng.randint(3, 8)
    edges = graph(rng, n)
    base = paths = power = isl.UnionMap(edges)
    for _ in range(n - 1):
        power = power.apply_range(base)
        paths = paths.union(power)
    yield "closure", edges, paths

    edges, paths = grid(rng)
    yield "closure", edges, paths


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seed", type=int, default=4321)
    parser.add_argument("--cases", type=int, default=100)
    args = parser.parse_args()
    if args.cases < 1:
        parser.error("expected a positive case count")
    rng = random.Random(args.seed)
    worker = Worker(timeout=5)
    count = 0
    try:
        for i in range(args.cases):
            for op, text, expected in checks(rng):
                status, _, result = worker.request(op, text)
                if status != "ok" or not expected.is_equal(type(expected)(result)):
                    raise AssertionError(
                        (args.seed, i, op, text, status, result, str(expected))
                    )
                count += 1
    finally:
        worker.close()
    print(f"{count} checks passed, {args.cases} exact symbolic grids, seed {args.seed}")


if __name__ == "__main__":
    main()
