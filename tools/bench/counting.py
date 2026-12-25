"""Compare public Python APIs on the same prepared integer domains."""

import argparse
import json
import operator
import random
from collections import defaultdict
from functools import partial
from itertools import product
from math import prod
from pathlib import Path
from statistics import median
from time import perf_counter_ns

import icosa
import islpy as isl

dim = isl.dim_type


def domains(seed, cases):
    rng = random.Random(seed)
    for _ in range(cases):
        n = rng.randint(-4, 9)
        a, b = rng.randint(-2, 2), rng.randint(1, 3)
        c, d = rng.randint(-3, 3), rng.randint(1, 4)
        yield (
            n,
            (
                f"[N] -> {{ T[i,j] : -3<=i<=N<=9 and -4<=j<=6 and {a}*i+{b}*j>=N"
                f" and j<=2*i+3 and (j{c:+d}*i)%{d}=0 }}"
            ),
        )


def reference_value(expression, n=None):
    """The value of a reference expression, at one parameter value if it has one."""
    point = isl.Point.zero(expression.get_domain_space())
    if n is not None:
        point = point.set_coordinate_val(dim.param, 0, n)
    return expression.eval(point).to_python()


def oracle(s, n, op):
    if op == "cardinality":
        return reference_value(s.card().coalesce(), n)
    if op == "maximum":
        return (
            s.card().coalesce().move_dims(dim.in_, 0, dim.param, 0, 1).max().to_python()
        )
    fixed = s.fix_val(dim.param, 0, n)
    if op == "count":
        return fixed.count_val().to_python()
    if op == "histogram":
        keys = []
        fixed.project_out(dim.set, 0, 1).foreach_point(
            lambda p: keys.append(p.get_coordinate_val(dim.set, 0).to_python())
        )
        return [
            ([j], fixed.fix_val(dim.set, 1, j).count_val().to_python())
            for j in sorted(keys)
        ]
    empty = fixed.is_empty()
    bounds = [(s.dim_min(i), s.dim_max(i)) for i in range(2)]
    return [None if empty else tuple(reference_value(x, n) for x in pair) for pair in bounds]


def rust(s, n, op):
    params = {"N": n}
    if op == "cardinality":
        return s.cardinality()(params)
    if op == "maximum":
        return s.cardinality().maximum()
    if op == "count":
        return s.count(params)
    if op == "histogram":
        return s.histogram(1, params)
    return [s.bounds(i)(params) for i in range(2)]


def measure(call, runs, evaluate=lambda x: x):
    """Check each result outside the timed interval, including built formulas."""
    answer = call()
    expected = evaluate(answer)
    samples = []
    for _ in range(runs):
        start = perf_counter_ns()
        value = call()
        samples.append(perf_counter_ns() - start)
        if evaluate(value) != expected:
            raise ValueError("non-repeatable query", call)
        del value  # Drop a compiled formula before starting the next timer.
    return answer, median(samples) / 1000


def queries(args):
    for n, text in domains(args.seed, args.cases):
        yield (
            "",
            n,
            text,
            None,
            ("bounds", "cardinality", "maximum", "count", "histogram"),
        )
    for n in args.triangles:
        yield (
            f" N={n}",
            n,
            "[N] -> { T[i,j] : 0<=j<=i<N }",
            max(n, 0) * (n + 1) // 2,
            ("count", "cardinality"),
        )

    for d in args.periods:
        n = 10**12
        k = n // d
        s1 = k * (k + 1) // 2
        s2 = k * (k + 1) * (2 * k + 1) // 6
        for dims, total in [
            (2, (n + 1) * (k + 1) - d * s1),
            (3, ((n + 1) * (n + 2) * (k + 1) - d * (2 * n + 3) * s1 + d * d * s2) // 2),
        ]:
            variables = ["i", "j", "k"][:dims]
            guard = " and ".join(f"{x}>=0" for x in variables)
            lhs = "+".join(variables[:-1] + [f"{d}*{variables[-1]}"])
            domain = f"[N]->{{T[{','.join(variables)}]:{guard} and {lhs}<=N}}"
            yield f" {dims}D d={d}", n, domain, total, ("cardinality",)


def barvinok(text):
    """Compile the reference count once for a single-parameter domain."""
    return partial(reference_value, isl.Set(text).card())


def check_cones():
    """Reuse each formula at ten parameter values on both sides of its facets."""
    rng = random.Random(1337)
    predicates = {"<=": operator.le, ">=": operator.ge, "=": operator.eq}
    checked = 0
    for case in range(48):
        d = rng.randint(257, 505)
        a, b = rng.randint(-9, 9), rng.randint(-10, 10)
        op = rng.choice(list(predicates))
        text = (
            "[N]->{T[x,y,z]: -2<=x<=2 and -2<=y<=2 and -2<=z<=2"
            f" and {a}*x+{b}*y+{d}*z {op} N}}"
        )
        domain = icosa.Set(text)
        size = domain.cardinality()
        axes = [(0,), (1, 2), (2, 2)][case % 3]
        moment = domain.moment(axes)
        reference = barvinok(text)
        points = list(product(range(-2, 3), repeat=3))
        values = [a * x + b * y + d * z for x, y, z in points]
        for n in (-2 * d - 5, -d, -d + 1, -1, 0, 1, d - 2, d, d + 1, 2 * d + 10):
            actual = size({"N": n})
            expected = reference(n)
            total = sum(predicates[op](v, n) for v in values)
            if not actual == expected == total:
                raise ValueError("cone mismatch", text, n, actual, expected, total)
            expected_sum = sum(
                prod(point[i] for i in axes)
                for point, v in zip(points, values)
                if predicates[op](v, n)
            )
            if moment({"N": n}) != expected_sum:
                raise ValueError("moment mismatch", text, n, axes, expected_sum)
            checked += 1
    print(f"{checked} cone counts matched Barvinok and enumeration")
    print(f"{checked} signed moments matched enumeration")


def check_fibers():
    """Compare each input with a separate parameterized set and direct sums."""
    checked = 0
    for stride in (2, 3, 5):
        for size in (2, 3, 4):
            period = stride * size
            residues = list(range(1, period, stride))
            # Include a redundant, finer class and vary the input translation.
            classes = [(r, period) for r in residues] + [(1, 2 * period)]
            rows = [
                f"T[x,y]:-3<=x<=5 and -2<=y<=3 and (x+2*y-k-{r})%{d}=0"
                for r, d in classes
            ]
            relation = icosa.Relation("{" + ";".join("A[k]->" + r for r in rows) + "}")
            fibers = relation.fibers(["k"])
            count = fibers.cardinality()
            moment = fibers.moment([0, 1])
            weighted = fibers.weighted(icosa.Relation("{T[x,y]->[x-3*y]}"))
            reference = barvinok("[k]->{" + ";".join(rows) + "}")
            for k in range(-8, 9):
                points = [
                    (x, y)
                    for x, y in product(range(-3, 6), range(-2, 4))
                    if (x + 2 * y - k - 1) % stride == 0
                ]
                params = {"k": k}
                if not count(params) == reference(k) == len(points):
                    raise ValueError("fiber count mismatch", rows, k)
                if moment(params) != sum(x * y for x, y in points):
                    raise ValueError("fiber moment mismatch", rows, k)
                if weighted(params) != sum(x - 3 * y for x, y in points):
                    raise ValueError("fiber weight mismatch", rows, k)
                checked += 1
    print(f"{checked} fiber counts matched Barvinok and enumeration")
    print(f"{2 * checked} mixed moments and weighted sums matched enumeration")


def projections():
    text = "[N]->{T[i]:exists(x,y:0<=i<=N and x>=0 and y>=0 and 1009*x+1013*y=i)}"
    samples = []
    for n in (-1, 0, 1008, 1009, 1013, 2022, 1020095, 1020096, 1022117, 10**12):
        # Coprimality gives each visible i exactly one witness with 0 <= x < 1013.
        counts = [max(0, (n - 1009 * x) // 1013 + 1) for x in range(1013)]
        total = sum(
            k * 1009 * x + 1013 * k * (k - 1) // 2 for x, k in enumerate(counts)
        )
        samples.append((n, sum(counts), total))
    yield text, samples

    for a, b in ((2, 3), (3, 5), (4, 6), (5, 7)):
        text = (
            "[N]->{T[i]:-8<=i<=N and exists(x,y:-3<=x<=3 and -3<=y<=3"
            f" and i={a}*x-{b}*y); T[i]:-8<=i<=N and i%3=1}}"
        )
        visible = {a * x - b * y for x, y in product(range(-3, 4), repeat=2)}
        visible.update(range(-8, 9, 3))
        samples = []
        for n in range(-9, 9):
            points = [i for i in visible if -8 <= i <= n]
            samples.append((n, len(points), sum(points)))
        yield text, samples


def check_projections():
    checked = 0
    for text, samples in projections():
        domain = icosa.Set(text)
        count = domain.cardinality()
        moment = domain.moment([0])
        weighted = domain.weighted(icosa.Relation("{T[i]->[2*i-1]}"))
        reference = barvinok(text)
        for n, size, total in samples:
            params = {"N": n}
            counts = (count(params), domain.count(params), reference(n))
            sums = (moment(params), domain.sum(0, params), weighted(params))
            if counts != (size, size, size) or sums != (total, total, 2 * total - size):
                raise ValueError(
                    "projection mismatch", text, n, counts, sums, size, total
                )
            checked += 1
    print(f"{checked} projected counts matched Barvinok and direct sums")
    print(f"{checked} projected moments and affine weights matched direct sums")


def fixed_image(case, n):
    """Describe the measured images independently of the Rust witness chart."""
    if case == "cube":
        return (
            f"{{T[s]:exists(x,y,z:0<=x<={n} and 0<=y<={n} and 0<=z<={n}"
            " and s=2*x+3*y+5*z)}"
        )
    if case in ("strips", "infeasible"):
        rows = [f"-1<=x+{2**i}*y+{4**i}*z<=1" for i in range(n)]
        if case == "infeasible":
            rows.append("x>=2")
        return "{T[x,y,z]:" + " and ".join(rows) + "}"
    return {
        "line": "{T[x,y,z]:1<=x<=3 and 3*x+3=2*y and 5*x+5=2*z}",
        "square": "{T[z]:exists(x,y:0<=x<=1 and 0<=y<=1 and z=2*x+2*y-5)}",
        "shear": "{T[y]:0<=y<=2 and exists(u,v:0<=u-11*v<=1 and 0<=v<=2)}",
    }[case]


def check_fixed_trials(paths):
    expected = {}
    limited = 0
    for path in paths:
        for line in path.read_text().splitlines():
            row = json.loads(line)
            if row["mode"] != "reference" or row["case"] in ("dyadic", "cancel"):
                continue
            if row.get("limit"):
                limited += 1
                continue
            if row.get("error") or row["stats"]["bounded"] != 1:
                raise ValueError("unsuccessful bounded trial", row)
            text = fixed_image(row["case"], row["size"])
            if text not in expected:
                expected[text] = reference_value(isl.Set(text).card())
            if int(row["answer"]) != expected[text]:
                raise ValueError("bounded projection mismatch", row, expected[text])
    if not expected:
        raise ValueError("no completed bounded trials")
    print(f"{len(expected)} distinct bounded images matched Barvinok, {limited} limited trials")


def triangles(k):
    axes = ",".join(f"x{i},y{i}" for i in range(k))
    guard = " and ".join(
        f"x{i}>=0 and y{i}>=0 and 17*x{i}+19*y{i}<=N" for i in range(k)
    )
    return f"[N]->{{T[{axes}]:{guard}}}"


def check_products(runs, log):
    """Time one product formula. Verify against independent 2D reference counts."""
    sizes = (-1, 0, 16, 17, 19, 100, 323)
    params = [{"N": n} for n in sizes]
    reference = barvinok(triangles(1))
    counts = [reference(n) for n in sizes]

    def sample(formula):
        return [formula(p) for p in params]

    for k in range(1, 5):
        text = triangles(k)
        domain = icosa.Set(text)
        formula, build_us = measure(domain.cardinality, runs, sample)
        values, batch_us = measure(partial(sample, formula), runs)
        expected = [count**k for count in counts]
        moment = domain.moment([0, 2 * k - 1])
        for n, p, value, target in zip(sizes, params, values, expected):
            points = [
                (x, y)
                for x in range(n // 17 + 1)
                for y in range((n - 17 * x) // 19 + 1)
            ]
            if not value == target == domain.count(p) == len(points) ** k:
                raise ValueError("product mismatch", text, n, value, target)
            if k == 1:
                total = sum(x * y for x, y in points)
            else:
                total = sum(x for x, _ in points) * sum(y for _, y in points)
                total *= len(points) ** (k - 2)
            if moment(p) != total:
                raise ValueError("product moment mismatch", text, n, total)
        row = {
            "domain": text,
            "op": "product",
            "n": sizes,
            "rust": values,
            "isl_factor_counts": counts,
            "rust_build_us": build_us,
            "rust_eval_us": batch_us / len(params),
        }
        print(json.dumps(row), file=log)
        print(
            f"{k} triangles, {len(params)} counts and moments matched   "
            f"icosa build {build_us:.2f} µs   evaluate {batch_us / len(params):.2f} µs"
        )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--projection-log", type=Path, nargs="+",
        help="also check fixed reference counts from count_scale.py JSONL files",
    )
    parser.add_argument("--seed", type=int, default=4321)
    parser.add_argument("--cases", type=int, default=48)
    parser.add_argument(
        "--triangles",
        type=int,
        nargs="+",
        default=[],
        metavar="N",
        help="also time triangular counts at these sizes",
    )
    parser.add_argument(
        "--periods",
        nargs="+",
        type=int,
        default=[],
        metavar="D",
        help="also count weighted 2D and 3D simplices at N=10^12",
    )
    for name, summary in [
        ("cones", "also check 3D signed cuts against enumeration"),
        ("fibers", "also check overlapping congruences, mixed moments and weighted fibers"),
        ("projections", "check visible counts, moments and weights with overlapping witnesses"),
        ("products", "check and time building and reusing products of 1–4 lattice triangles"),
    ]:
        parser.add_argument(f"--check-{name}", action="store_true", help=summary)
    parser.add_argument("--runs", type=int, default=5)
    parser.add_argument(
        "--output", type=Path, default=Path("target/bench/counting.jsonl")
    )
    args = parser.parse_args()
    if not hasattr(isl.Set, "card"):
        parser.error("this comparison requires islpy with Barvinok support")
    if min(args.cases, args.runs, *args.periods) < 1:
        parser.error("cases, runs and periods must be positive")
    args.output.parent.mkdir(exist_ok=True, parents=True)
    times = defaultdict(list)
    with args.output.open("w") as log:
        for label, n, text, formula, ops in queries(args):
            left, right = icosa.Set(text), isl.Set(text)
            for op in ops:
                actual, a = measure(partial(rust, left, n, op), args.runs)
                expected, b = measure(partial(oracle, right, n, op), args.runs)
                row = {
                    "domain": text,
                    "n": n,
                    "op": op,
                    "rust_us": a,
                    "isl_us": b,
                    "rust": actual,
                    "isl": expected,
                }
                print(json.dumps(row), file=log)
                if actual != expected:
                    raise ValueError("query mismatch", row)
                if formula is not None and actual != formula:
                    raise ValueError("formula mismatch", row)
                times[op + label].append((a, b))
        if args.check_products:
            check_products(args.runs, log)
    print(isl.isl_version().strip(), "median prepared query in µs")
    for op, samples in times.items():
        a, b = map(median, zip(*samples))
        print(f"{op:12} {len(samples)} matched   icosa {a:.2f}   islpy {b:.2f}")
    if args.check_cones:
        check_cones()
    if args.check_fibers:
        check_fibers()
    if args.check_projections:
        check_projections()
    if args.projection_log:
        check_fixed_trials(args.projection_log)


if __name__ == "__main__":
    main()
