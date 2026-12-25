"""Seeded integer set checks against complete small-domain enumeration."""

import argparse
import itertools
import random

from run import matrix, run, syntax


def case(rng, shift=0):
    n = rng.randint(1, 3)
    rows = [(">=", {i: sign}, 3) for i in range(n) for sign in (-1, 1)]
    for _ in range(rng.randint(1, 7)):
        terms = {i: rng.randint(-5, 5) for i in range(n)}
        rows.append((rng.choice((">=", ">=", ">=", "=")), terms, rng.randint(-8, 8)))

    def contains(point):
        for kind, coefficients, c in rows:
            value = c + sum(a * point[i] for i, a in coefficients.items())
            if value < 0 or (kind == "=" and value):
                return False
        return True

    points = itertools.product(range(-3, 4), repeat=n)
    expected = next(filter(contains, points), None)
    # Translate after enumeration so widening and cancellation are checked
    # against the same small-domain oracle, including for negative optima.
    delta = [shift * (-1)**i for i in range(n)]
    rows = [(kind, terms, c - sum(delta[i] * a for i, a in terms.items()))
            for kind, terms, c in rows]
    if expected is not None:
        expected = tuple(x + d for x, d in zip(expected, delta))
    text, packed = syntax(n, rows), matrix(n, rows)
    return text, packed, expected


def domain(rng, pieces):
    """Overlapping pieces with signed floors and coupled congruences."""
    clauses = []
    points = set()
    for _ in range(pieces):
        a = rng.choice((-3, -2, -1, 1, 2, 3))
        b, c = rng.randint(-5, 5), rng.randint(-5, 5)
        d, m = rng.randint(2, 5), rng.randint(2, 7)
        residue = rng.randrange(m)
        clauses.append(
            f"[x,y]: -2<=x<=2 and -2<=y<=2 and (x{a:+d}*y{b:+d})%{m}={residue}"
            f" and floor((x-y{c:+d})/{d})<=y"
        )
        for x, y in itertools.product(range(-2, 3), repeat=2):
            if (x + a * y + b) % m == residue and (x - y + c) // d <= y:
                points.add((x, y))
    return "{" + "; ".join(clauses) + "}", points


def literal(points, axes):
    if not points:
        return "{[" + ",".join(axes) + "]:false}"
    return "{" + "; ".join("[" + ",".join(map(str, p)) + "]" for p in sorted(points)) + "}"


def check_domains(args):
    # Keep the linear sequence reproducible when either generator changes.
    rng = random.Random(args.seed)
    checks = 0
    for index in range(args.cases):
        left, a = domain(rng, 2)
        right, b = domain(rng, 1)
        expected = {
            "union": literal(a | b, "xy"),
            "intersection": literal(a & b, "xy"),
            "difference": literal(a - b, "xy"),
            "project": literal({(y,) for _, y in a}, "y"),
            "lexmin": " ".join(map(str, min(a))) if a else "empty",
        }
        for op, answer in expected.items():
            data = f"{left}\n{right}\n{answer}\n"
            for engine in ("icosa", "isl"):
                result = run(engine, op, data, args, 1)
                if result["status"] != "ok":
                    raise RuntimeError((args.seed, index, engine, op, data, result))
                checks += 1
    return checks


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seed", type=int, default=4321)
    parser.add_argument("--cases", type=int, default=100)
    parser.add_argument("--shift", type=int, default=0)
    parser.set_defaults(runs=1, timeout=5)
    args = parser.parse_args()
    if 15 * abs(args.shift) + 8 >= 2**63:
        parser.error("translated constants must fit the signed 64-bit native input")
    rng = random.Random(args.seed)
    checks = 0
    for index in range(args.cases):
        text, packed, point = case(rng, args.shift)
        operations = [("empty", str(point is None).lower()), ("sample", str(point is not None).lower())]
        operations.append(("lexmin", "empty" if point is None else " ".join(map(str, point))))
        for op, expected in operations:
            data = f"{text}\n{text}\n{expected}\n{packed}\n{packed}\n"
            for engine in ("icosa", "isl", "mlir"):
                result = run(engine, op, data, args, 1)
                if result["status"] != "ok":
                    raise RuntimeError((args.seed, index, engine, op, text, expected, result))
                checks += 1
    checks += check_domains(args)
    print(f"{checks} checks passed on {args.cases} systems and {args.cases} domain pairs with seed {args.seed}, shift {args.shift}")


if __name__ == "__main__":
    main()
