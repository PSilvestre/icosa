"""Run the notebooks and check every result and plot, with loops where this is practical."""

import html
import re
import runpy
import subprocess
import unittest
from itertools import chain, pairwise, product
from math import ceil, floor
from pathlib import Path
from tempfile import NamedTemporaryFile, TemporaryDirectory

import icosa as ic
from bs4 import BeautifulSoup
from lesson import CHAPTERS, filename
from playground import execute
from reading import DEFAULT_PROGRAM, course

HERE = Path(__file__).parent
TEXT = r'<pre class="result.*?>(?P<text>.*?)</pre>'
PLOT = r"<svg(?P<plot>.*?)</svg>"
PRODUCTS = set(product(range(4), repeat=2))


def drawn(svg):
    """Return the points of a plot and its arrows as pairs, or count the circles of a chart."""

    def points(pattern):
        for match in re.findall(pattern, svg):
            ends = zip(match[::2], match[1::2])
            yield tuple(
                (name, *map(int, filter(None, p.split(",")))) for name, p in ends
            )

    point = r"(\w*)\[([-\d,]*)\]"
    found = {p for (p,) in points(f'aria-label="{point}"')}
    found |= set(points(f"<title>{point} → {point}</title>"))
    if not found:
        circles = re.findall(r'<circle [^>]*fill="(.*?)"', svg)
        if not circles:
            raise ValueError("this kind of plot needs its own check")
        return {
            "filled": len(circles) - circles.count("none"),
            "open": circles.count("none"),
        }
    return found


def run(name):
    """Return the notebook's variables and its results in reading order."""
    outputs, variables = runpy.run_path(str(HERE / name))["app"].run()
    results = []
    for output in outputs:
        # A folded solution is stored as JSON inside an attribute, so decode it first.
        markup = getattr(output, "text", "")
        for _ in range(3):
            markup = html.unescape(markup)
        markup = markup.replace('\\"', '"').replace("\\n", "\n")
        for match in re.finditer(f"{TEXT}|{PLOT}", markup, re.DOTALL):
            shown = match["text"]
            results.append(drawn(match["plot"]) if shown is None else shown.strip())
    return variables, results


def runs(order):
    """Check printed loops by running them. They must emit the instances in this order."""

    def check(shown):
        shown = re.sub(r"(\[[^]]*\]) if ([^:∪]+)", r"*[\1] * (\2)", shown)
        source = re.sub(
            r"in (.*):(?=\n)",
            lambda m: f"in span({m[1].replace(' ∪ ', ', ')}):",
            re.sub(r"emit (\w+)\[(.*)\]", r'emit("\1", \2)', shown),
        )
        found = []
        scope = {
            "ceil": ceil,
            "floor": floor,
            "span": lambda *parts: chain(
                *(range(low, high + 1) for low, high in parts)
            ),
            "emit": lambda *instance: found.append(instance),
        }
        with NamedTemporaryFile("w", suffix=".py") as file:
            file.write(source)
            file.flush()
            runpy.run_path(file.name, scope)
        assert found == list(order), found

    return check


def grid(condition, name="A", low=-9, high=16):
    return {(name, *p) for p in product(range(low, high), repeat=2) if condition(*p)}


class Course(unittest.TestCase):
    maxDiff = None

    def compare(self, results, expected):
        for number, (shown, answer) in enumerate(zip(results, expected)):
            with self.subTest(result=number):
                if callable(answer):
                    answer(shown)
                else:
                    self.assertEqual(shown, answer)
        self.assertEqual(len(results), len(expected))


class Sets(Course):
    def test_results(self):
        v, results = run("01_sets.py")
        triangle = grid(lambda i, j: 0 < i < j < 8)
        square = grid(lambda i, j: 4 < i < 8 and 0 < j < 4)
        window = grid(lambda i, j: 0 <= i < 8 and 0 <= j < 8)
        self.compare(
            results,
            [
                "{ A[i,j] : 1 <= i and i + 1 <= j < 8 }",
                triangle,
                "3",
                "[('A', [1, 2]), ('A', [1, 3]), ('A', [2, 3])]",
                {p for p in window if p[1] <= p[2]},
                {("A", i, j) for j in range(4) for i in range(j, 7 - j)},
                grid(lambda i, j: abs(i - 3) + abs(j) <= 3),
                {p for p in window if p[1] + p[2] not in range(0, 15, 3)},
                "True",
                "True",
                {p for p in window if p[1] % 4 // 2 == p[2] % 4 // 2},
                (
                    "{ A[i,j] : 1 <= i and i + 1 <= j < 8;\n"
                    "  A[i,j] : 5 <= i < 8 and 1 <= j < 4 }"
                ),
                triangle | square,
                {p for p in window if 0 in p or 7 in p},
                "(True, True)",
                "False",
                grid(lambda i, j: i > 0 and j > 0 and i + j < 6)
                | {("B", i) for i in range(4)},
                "[N] -> { A[i,j] : 0 <= i and i <= j < N }",
                grid(lambda i, j: 0 <= i <= j < 5),
                "(True, [N] -> { A[i,j] : 0 <= i and N <= j < N + 1 and i <= j })",
            ],
        )
        self.assertFalse(triangle & square)
        for n in range(-2, 5):
            small, large = (grid(lambda i, j, m=m: 0 <= i <= j < m) for m in (n, n + 1))
            for name, points in (("symbolic", small), ("larger", large)):
                found = v[name].bind({"N": n}).points()
                self.assertEqual({(a, *p) for a, p in found}, points)
            self.assertEqual(small == large, n < 0)


ORDERS = {
    "schedule": lambda n, p: (n == "T", *p),
    "zeros_last": lambda n, p: (n == "S", *p),
    "interchanged": lambda n, p: (n == "T", *p[::-1]),
    "j_backwards": lambda n, p: (n == "T", p[0], -p[-1]),
    "i_backwards": lambda n, p: (n == "T", -p[0], p[-1]),
    "parallel_j": lambda n, p: (n == "T", p[0]),
    "parallel_diagonal": lambda n, p: (n == "T", sum(p)),
}


class Programs(Course):
    def test_results(self):
        v, results = run("03_programs.py")
        four = range(4)
        first = [("S", i) for i in range(7)]
        second = [("T", *p) for p in sorted(PRODUCTS)]
        self.compare(
            results,
            [
                {*first, *second},
                {("R", i, j) for i in range(8) for j in range(i, 8, 2)},
                "[('T', [3, 2]), ('T', [3, 3])]",
                runs(first + second),
                runs(first + [("T", i, j) for j in four for i in four]),
                runs(
                    [x for i in four for x in [("U", i), *(("V", i, j) for j in four)]]
                ),
                runs(
                    [("U", 3 - i) for i in four] + [("V", *p) for p in sorted(PRODUCTS)]
                ),
                "[('A', [2]), ('B', [1]), ('Z', [3])]",
                repr([("S", [3]), *(("T", [i, 3 - i]) for i in four)]),
                repr([("p", [i]) for i in range(8) if i in range(4, 12)]),
                "True",
                "([('Z', [6])], [('S', [6]), ('T', [3, 3])])",
                (
                    "[N] -> { F[i] : N - 2 >= 0 and 0 <= i < 1;\n"
                    "  F[i] : N - 2 >= 0 and N - 1 <= i < N }"
                ),
            ],
        )
        for n in range(1, 6):
            wrong = (
                {i for i in range(n) if not {i - 1, i, i + 1} <= set(range(n))}
                if n > 1
                else set()
            )
            found = v["filter_reads"].preimage(v["outside"]).bind({"N": n}).points()
            self.assertEqual({i for _, [i] in found}, wrong)


def pairs(found, source="A", target="B"):
    """Print pairs of points as Icosa does."""
    return repr([((source, list(a)), (target, list(b))) for a, b in found])


class Relations(Course):
    def test_results(self):
        _, results = run("02_relations.py")
        smaller = [((i,), (j,)) for i in range(3) for j in range(i + 1)]
        square = grid(lambda i, j: i in range(4) and j in range(4))
        closed = grid(lambda i, j: i in range(4) and j in range(4), "")
        self.compare(
            results,
            [
                pairs(smaller),
                repr(tuple([(n, [i]) for i in range(3)] for n in "AB")),
                "{ A[i] -> B[u] : u = 2 * i }",
                pairs([((i,), (2 * i,)) for i in range(3)]),
                repr([("B", [j]) for j in range(3)]),
                repr([("A", [i]) for i in range(1, 3)]),
                pairs(sorted((b, a) for a, b in smaller), "B", "A"),
                square | {(p, (*p[:1], p[1] + 1, p[2])) for p in square if p[1] < 3},
                square | {(p, (*p[:2], p[2] - 1)) for p in square if p[2] > 0},
                "{ A[i] -> C[u] : u = 2 * i + 1 }",
                "8",
                (
                    f"({pairs([((3,), (5,))], 'A', 'A')}, "
                    f"{pairs([((1,), (3,)), ((3,), (5,))], 'A', 'A')})"
                ),
                pairs(
                    [
                        ((a,), (b,))
                        for a in range(4)
                        for b in range(4)
                        if a // 2 == b // 2
                    ],
                    "A",
                    "A",
                ),
                repr([("A", list(p[1:])) for p in sorted(closed) if p[1:] > (2, 2)]),
                square
                | {
                    (a, b)
                    for a in square
                    for b in square
                    if sum(a[1:]) == sum(b[1:]) and a < b
                },
                "{ A[i] -> A[u] : i + 1 <= u }",
                "(True, False, { A[i] -> A[u] : (u) mod 2 = 0 })",
                "(True, False)",
            ],
        )


class Transformations(Course):
    """Compare each schedule with the product's dependences and with its running order."""

    def distances(self, time):
        return repr(
            [
                list(d)
                for d in sorted(
                    {
                        tuple(b - a for a, b in zip(time(*x), time(*y)))
                        for x, y in self.flow
                    }
                )
            ]
        )

    def order(self, time, instances):
        return sorted(instances, key=lambda x: time(*x))

    def test_results(self):
        _, results = run("05_transformations.py")
        zeros = [("S", i) for i in range(7)]
        products = [("T", *p) for p in sorted(PRODUCTS)]
        every = zeros + products
        cell = lambda x: sum(x[1:])
        self.flow = [
            pair
            for k in range(7)
            for pair in pairwise(x for x in every if cell(x) == k)
        ]

        def times(first, second):
            return lambda n, *p: first(*p) if n == "S" else second(*p)

        def chain(order):
            return set(order) | set(pairwise(order))

        original = times(lambda i: (0, i, 0), lambda i, j: (1, i, j))
        reverse = times(lambda i: (0, i, 0), lambda i, j: (1, i, -j))
        diagonals = times(lambda i: (i, 0, 0), lambda i, j: (i + j, 1, i))
        split = times(lambda i: (0, i, 0), lambda i, j: (1, i + j, i))
        blocks = times(lambda i: (0, i), lambda i, j: (1, i // 2, -j // 2, i, -j))
        square = sorted(PRODUCTS)
        needs = {
            (a, b)
            for a in square
            for b in square
            if (b[0] - a[0], b[1] - a[1]) in {(1, 0), (0, 1)}
        }
        named = lambda name, points: {(name, *p) for p in points}
        skew = lambda p: ("", sum(p), p[0])
        by_tile = sorted(square, key=lambda p: (p[0] // 2, p[1] // 2, *p))
        run_all = lambda time, items=every: runs(self.order(time, items))
        self.compare(
            results,
            [
                self.distances(original),
                self.distances(reverse),
                self.distances(times(lambda i: (0, i, 0), lambda i, j: (1, j, i))),
                "RAW requires T[0,1] before T[1,0] at {}",
                runs([("M", i, j) for j in range(4) for i in range(4)]),
                self.distances(times(lambda i: (i, 0, 0), lambda i, j: (i, 1, j))),
                self.distances(diagonals),
                run_all(diagonals),
                "[True, False, False]",
                run_all(split),
                named("G", square) | {(("G", *a), ("G", *b)) for a, b in needs},
                runs([("G", *p) for p in sorted(square, key=skew)]),
                {skew(p) for p in square} | {(skew(a), skew(b)) for a, b in needs},
                "[False, True]",
                "[True, False, False]",
                "[False, True]",
                runs([("R", i) for i in range(10)]),
                runs([("M", *p) for p in by_tile]),
                chain([("M", *p) for p in by_tile]),
                "RAW requires T[0,2] before T[1,1] at {}",
                run_all(blocks),
                chain(self.order(blocks, products)),
                "True",
                (
                    "[Band(path=[], levels=0..3, permutable=False, "
                    "coincident=[False, False, True])]"
                ),
                "(False, True)",
                run_all(blocks),
                "RAW requires S[0] before T[0,0] at {}",
                "(True, False)",
            ],
        )


class Dependences(Course):
    """Replay the product with a plain list of accesses."""

    def result(self, order):
        total = [0] * 7
        for name, p in sorted(self.instances, key=lambda x: ORDERS[order](*x)):
            if name == "S":
                total[p[0]] = 0
            else:
                total[sum(p)] += (p[0] + 1) * (p[1] + 5)
        return total

    def test_results(self):
        v, results = run("04_dependences.py")
        self.instances = [("S", (i,)) for i in range(7)]
        self.instances += [("T", p) for p in sorted(PRODUCTS)]
        writes = {
            (a, b)
            for a in self.instances
            for b in self.instances
            if sum(a[1]) == sum(b[1])
        }
        time = ORDERS["schedule"]
        memory = {(a, b) for a, b in writes if b[0] == "T" and time(*a) < time(*b)}
        value = {
            (a, b)
            for a, b in memory
            if not any((a, c) in memory and (c, b) in memory for c in self.instances)
        }

        def pairs(relation):
            return {
                ((a, tuple(p)), (b, tuple(q))) for (a, p), (b, q) in relation.pairs()
            }

        def between_products(relation):
            arrows = {(("T", *p), ("T", *q)) for (a, p), (_, q) in relation if a == "T"}
            return {("T", *p) for p in PRODUCTS} | arrows

        def sources(relation, reader):
            return repr(
                [(a, list(p)) for (a, p), b in sorted(relation) if b == ("T", reader)]
            )

        def listed(relation):
            return repr(
                [((a, list(p)), (b, list(q))) for (a, p), (b, q) in sorted(relation)]
            )

        broken = {
            name: {(a, b) for a, b in value if when(*a) >= when(*b)}
            for name, when in ORDERS.items()
        }
        self.assertEqual([len(b) for b in broken.values()], [0, 7, 9, 0, 9, 0, 9])
        for name in ORDERS:
            self.assertEqual(pairs(v["violated"](v[name])), broken[name], name)
        for name in ("zeros_last", "interchanged", "j_backwards", "i_backwards"):
            self.assertEqual(v["run"](v[name]), self.result(name), name)
        self.assertEqual(self.result("interchanged"), self.result("schedule"))
        self.assertEqual(pairs(v["flow"]), memory)
        self.assertEqual(pairs(v["facts"].raw), value)
        self.assertTrue(v["facts"].war.is_empty())

        lost = [(("U", [i]), ("W", [i + 1])) for i in range(3)]
        self.compare(
            results,
            [
                "[(('P', []), ('R', []))]",
                "([(('R', []), ('Q', []))], [(('P', []), ('Q', []))])",
                (
                    "{ S[i] -> T[u,v] : i = u + v and 0 <= u < 4 and 0 <= v < 4;\n"
                    "  T[i,j] -> T[u,v] : i = -j + u + v and 0 <= i and j < 4 "
                    "and i + 1 <= u < 4 and 0 <= v }"
                ),
                between_products(memory),
                sources(memory, (2, 1)),
                sources(value, (2, 1)),
                between_products(value),
                "True",
                sources(value, (0, 3)),
                repr(self.result("schedule")),
                repr(self.result("zeros_last")),
                listed(broken["zeros_last"]),
                between_products(broken["interchanged"]),
                "True",
                "(True, False)",
                "True",
                "False",
                "True",
                repr((lost, [])),
                "[(('D', []), ('F', [])), (('E', []), ('F', []))]",
                "[(('E', []), ('F', []))]",
                "RAW requires S[0] before T[0,0] at {}",
            ],
        )

    def test_table_of_accesses(self):
        """Check each effect that the table states."""
        x, old, new, read = (ic.Relation(f"{{ {s}[] -> x[] }}") for s in "xDEF")
        cell = x.range()

        def facts(times="{ D[] -> [0]; E[] -> [1]; F[] -> [2] }", **accesses):
            schedule = ic.Relation(times)
            return ic.Accesses(**accesses).analyze(
                schedule.domain(), ic.Times(schedule)
            )

        def sources(f):
            return [a for (a, _), _ in f.raw.pairs()]

        self.assertEqual(
            sources(facts(must_writes=old, may_writes=new, reads=read)), ["D", "E"]
        )
        released = facts(must_writes=old, kills=new, reads=read)
        self.assertEqual(sources(released), [])
        rewritten = facts(
            "{ D[] -> [0]; E[] -> [1]; G[] -> [2]; F[] -> [3] }",
            must_writes=old | ic.Relation("{ G[] -> x[] }"),
            kills=new,
            reads=read,
        )
        self.assertTrue(rewritten.killed.is_empty())
        self.assertEqual(released.killed.pairs(), [(("F", []), ("x", []))])
        self.assertEqual(
            facts(reads=read).live_in, facts(reads=read, entry=cell).live_in
        )
        self.assertEqual(facts(reads=read, entry=cell).live_in, read)
        facts(reads=read, entry=cell).problem()
        with self.assertRaises(ValueError):
            facts(reads=read).problem()
        self.assertEqual(facts(must_writes=old | new, exit=cell).live_out, new)
        tie = facts(
            "{ D[] -> [0]; E[] -> [0]; F[] -> [1] }", must_writes=old | new, reads=read
        )
        self.assertEqual(sources(tie), ["D", "E"])
        self.assertEqual(len(tie.ambiguous.pairs()), 2)
        with self.assertRaises(ic.Violation):
            tie.problem()


class Scheduling(Course):
    def test_results(self):
        v, results = run("06_scheduling.py")
        zeros = [("S", i) for i in range(7)]
        products = [("T", *p) for p in sorted(PRODUCTS)]
        four = range(4)

        def by_row(x):
            return (0, -x[1], 0) if x[0] == "S" else (x[1], -x[2], 1)

        def both(shown):
            joint, separate = shown.split("\n\n")
            runs([(name, i) for i in four for name in "PQ"])(joint)
            runs([(name, i) for name in "PQ" for i in four])(separate)

        chain = [("U", i) for i in four]
        self.compare(
            results,
            [
                runs(sorted(zeros + products, key=by_row)),
                (
                    "[Band(path=[], levels=0..2, permutable=True, "
                    "coincident=[False, True])]"
                ),
                "[DependenceWitness(RAW requires S[4] before T[1,3]), None]",
                (
                    "{ S[i] -> [u,v,w,b3,b4] : i = u and i = b3 and 0 = v and 0 = w "
                    "and 0 = b4 and 0 <= i < 7;\n"
                    "  T[i,j] -> [u,v,w,b3,b4] : i = -j + u and i = v and i = b3 and "
                    "j = b4 and 1 = w and 0 <= i < 4 and 0 <= j < 4 }"
                ),
                "([False, True], [True, False])",
                runs([*chain, ("V",)]),
                runs([chain[0], ("V",), *chain[1:]]),
                runs(zeros + products),
                both,
                repr([[("G", [i, k - i]) for i in range(k + 1)] for k in range(3)]),
                repr([sum(1 for i in range(5) if i + n < 5) for n in range(5)]),
                (
                    "Stalled: cannot extend the selected affine bands within the "
                    "configured bounds"
                ),
                (
                    "[DependenceWitness(pq requires P[] before Q[]), "
                    "DependenceWitness(qr requires Q[] before R[]), "
                    "DependenceWitness(rp requires R[] before P[])]"
                ),
                "['rp']",
                (
                    "[DependenceWitness(down requires U[2] before U[1] at N=3), "
                    "DependenceWitness(down requires U[1] before U[0] at N=3), "
                    "DependenceWitness(ends requires U[0] before U[2] at N=3)]"
                ),
                "Exhausted: no schedule in the selected affine family",
                "(None, 'for t0 in [-2, 0]:\n    x0 = -t0\n    emit U[x0]')",
                "Limit: work limit reached: request work",
            ],
        )
        for (name, p), (_, time) in v["close"].map().pairs():
            expected = [*p, 0, 0, *p, 0] if name == "S" else [sum(p), p[0], 1, *p]
            self.assertEqual(time, expected)
        self.assertIsNone(v["ring"].diagnose_cycle(N=2))
        parallel = ic.Solver.pluto(goals=ic.Goals().parallel({"RAW": 1}))
        self.assertEqual(v["problem"].solve(parallel).map(), v["close"].map())


class Solvers(Course):
    def test_results(self):
        v, results = run("07_solvers.py")
        triangle = [(i, j) for i in range(7) for j in range(i + 1)]
        square = grid(lambda i, j: i in range(4) and j in range(4), "G")
        window = range(-3, 4)

        def early(a, b):
            return [p for p in triangle if 6 + a * p[0] + b * p[1] < 0]

        for a, b in product(window, repeat=2):
            u, w, z = v["multipliers"](a, b)
            for i, j in triangle:
                self.assertEqual(u * (6 - i) + w * (i - j) + z * j, 6 + a * i + b * j)
            found = [tuple(p) for _, p in v["too_early"](a, b).points()]
            self.assertEqual(found, early(a, b))
        self.compare(
            results,
            [
                repr([("R", [i, j]) for i, j in early(0, -2)]),
                "True",
                {("Row", a, b) for a in window for b in window if not early(a, b)},
                repr(((1, 3, 0), not early(2, -3))),
                repr([(1, -1, 2), (6, 0) in early(-2, 3)]),
                square
                | {(p, ("G", p[1] + 1, p[2])) for p in square if p[1] < 3}
                | {(p, ("G", p[1], p[2] + 1)) for p in square if p[2] < 3},
                (
                    "{ G[i,j] -> [u,v,w,b3,b4] : i = u and i = b3 and j = v and j = b4 "
                    "and 0 = w and 0 <= i < 4 and 0 <= j < 4 }"
                ),
                "(True, [False, False])",
                (
                    "({ G[i,j] -> [u,v,w,b3] : i = -j + u and i = w and j = b3 and "
                    "0 = v and 0 <= i < 4 and 0 <= j < 4 }, (True, [False]))"
                ),
                "[(True, [True, False]), (True, [False])]",
                (
                    "[{ G[i,j] -> [u,v,w,b3,b4] : i = -j + v and i = u and i = b3 and "
                    "j = b4 and 0 = w and 0 <= i < 4 and 0 <= j < 4 }, "
                    "{ G[i,j] -> [u,v,w,b3] : i = w and j = -2 * i + u and j = b3 and "
                    "0 = v and 0 <= i < 4 and 0 <= j < 4 }]"
                ),
                "[(True, [True, False]), (True, [False])]",
                runs(
                    [("S", i) for i in range(7)] + [("T", *p) for p in sorted(PRODUCTS)]
                ),
            ],
        )


class Projection(Course):
    def test_results(self):
        v, results = run("08_projection.py")
        square = set(product(range(4), repeat=2))
        marked = square - {(2, 1), (0, 3)}
        complete = [i for i in range(4) if all((i, j) in marked for j in range(4))]
        self.compare(
            results,
            [
                "([N] -> { A[i] : 0 <= i < N }, [N] -> { A[i] : 0 <= i < N })",
                "{ A[i] : (i) mod 2 = 0 and 0 <= i < 7 }",
                "[N] -> { A[i,j] : 0 <= i and i + 1 <= j < N }",
                {("A", *p) for p in marked},
                repr([("A", [i]) for i in complete]),
                "[N] -> { X[i] : 3 <= i < N and i < 4 }",
                repr([("A", list(min(p for p in square if sum(p) >= 2)))]),
                "[N] -> { Column[i] -> [u] : 0 <= i and N - 1 <= u < N and i <= u }",
                "True",
                "{ A[i] -> T[u,v] : i = u and 3 = v and 0 <= i < 4 }",
                "[None, (0, 0), (0, 3)]",
                "{ X[i] : i < 4 }",
                "{ X[i] : (i) mod 2 = 0 }",
                ("({ A[i] : (-i) mod 4 = 0 and 0 <= i < 9 }, { A[i] : 0 <= i < 9 })"),
                "{ A[i,j] : j = 2 * i }",
                {("A", *p) for p in square if sum(p) <= 3},
                "[('0', '7/3'), ('7/2', '0'), ('0', '0')]",
            ],
        )
        for n in range(4, 8):
            missing = v["array"] - v["written"].range()
            self.assertEqual(missing.bind({"N": n}).points(), [("X", [3])])


class Counting(Course):
    def test_results(self):
        _, results = run("09_counting.py")

        def count(condition, size=16):
            return [
                sum(condition(i, j, n) for i in range(2 * n) for j in range(2 * n))
                for n in range(size)
            ]

        triangle = count(lambda i, j, n: i <= j < n)
        self.compare(
            results,
            [
                "(True, False)",
                (
                    "(True, True, { B[i,j] -> A[u] : j = -4 * i + u and 0 <= u < 10 "
                    "and 4 * i <= u < 4 * i + 4 })"
                ),
                "(False, [('M', [1, 0])])",
                (
                    "{ Input[i] -> [u] : u = 2 * i and 1 <= i < 5;\n"
                    "  Input[i] -> [u] : u = i + 4 and i < 9 and u < 2 * i }"
                ),
                repr([("Input", [n]) for n in range(4, 9)]),
                repr(triangle[:6]),
                "True",
                repr([(c, c) for c in count(lambda i, j, n: i < n and j < n + i, 5)]),
                repr([len(range(0, n, 3)) for n in range(10)]),
                "True",
                repr(
                    [
                        sum(2 * i + 1 for i in range(n) for j in range(i, n))
                        for n in range(6)
                    ]
                ),
                "[N] -> { [] : N - 6 >= 0 }",
                repr(next(n for n in range(1, 16) if 3 * n < triangle[n])),
            ],
        )


class Memory(Course):
    """Replay the storage with a list of cells."""

    def replay(self, size, reach):
        """Whether each read finds its value when value i is stored in cell i % size."""
        cells = {}
        for i in range(8):
            cells[i % size] = i
            if any(cells.get(j % size) != j for j in range(max(0, i - reach), i + 1)):
                return "read_conflict"
        return "safe"

    def peak(self, steps):
        """The bytes of the values of 8 bytes that steps of (reads, writes) keep live."""
        spans = []
        for start, (_, writes) in enumerate(steps):
            for cell in writes:
                last = start
                for step in range(start + 1, len(steps)):
                    if cell in steps[step][0]:
                        last = step
                    if cell in steps[step][1]:
                        break
                spans.append(range(start, last + 1))
        return 8 * max(
            sum(step in span for span in spans) for step in range(len(steps))
        )

    def test_results(self):
        _, results = run("10_memory.py")
        four, seven = range(4), range(7)
        write = [((), (i,)) for i in four]
        read = [((i,), ()) for i in four]
        by_element = [step for i in four for step in (write[i], read[i])]
        zero = [((), (k,)) for k in seven]
        send = [((k,), ()) for k in seven]
        add = [[((k,), (k,))] * sum(i + j == k for i, j in PRODUCTS) for k in seven]
        at_the_end = [
            *zero,
            *(((i + j,), (i + j,)) for i, j in sorted(PRODUCTS)),
            *send,
        ]
        by_diagonal = [step for k in seven for step in (zero[k], *add[k], send[k])]
        zeros_first = [*zero, *(step for k in seven for step in (*add[k], send[k]))]
        self.compare(
            results,
            [
                "{'t[]': 3, 't[i]': 0, 't[i % 2]': 2}",
                "[(('U', [0]), ('W', [2])), (('U', [1]), ('W', [3]))]",
                repr([self.peak(by_element), self.peak(write + read)]),
                repr(self.peak(write + read[::-1])),
                repr([self.peak(at_the_end), self.peak(by_diagonal)]),
                "16",
                repr(self.peak(zeros_first)),
                repr([self.replay(size, 1) for size in (1, 2, 3)]),
                "OrderWitness(R[1] before W[1] at {}, reversed)",
                repr([self.replay(size, 2) for size in (1, 2, 3)]),
                "('read_conflict', 'safe')",
                "read_conflict",
            ],
        )


class Footprints(Course):
    def test_results(self):
        _, results = run("11_footprints.py")

        def tiles(size, reach=1):
            return [
                sorted(
                    {
                        i + d
                        for i in range(8)
                        if i // size == t
                        for d in range(reach + 1)
                    }
                )
                for t in range(ceil(8 / size))
            ]

        def work(size, reach=1):
            return sum(map(len, tiles(size, reach)))

        def missing(reach):
            return [
                ((device,), (j,))
                for device in range(2)
                for j in range(8)
                if j // 4 != device
                and any(abs(i - j) <= reach for i in range(8) if i // 4 == device)
            ]

        costs = {s: (work(s), len(tiles(s)[0])) for s in (1, 2, 3, 4, 5, 8)}
        best = [
            size
            for size, (a, b) in costs.items()
            if not any(
                c <= a and d <= b and (c, d) != (a, b) for c, d in costs.values()
            )
        ]
        middle = repr([("M", [i]) for i in (2, 3, 4)])
        sums = [("Sum", [i]) for i in range(4)] + [("x", [0]), ("x", [2])]
        self.compare(
            results,
            [
                middle,
                middle,
                pairs(
                    [((t,), (m,)) for t, tile in enumerate(tiles(4)) for m in tile],
                    "Tile",
                    "M",
                ),
                repr({size: work(size) for size in (1, 2, 4, 8)}),
                repr((work(4, 2), 10)),
                repr(next(size for size in (1, 2, 4, 8) if work(size) - 9 <= 2)),
                pairs(missing(1), "Device", "x"),
                pairs([((0,), (1,)), ((1,), (0,))], "Device", "Device"),
                pairs(missing(2), "Device", "x"),
                repr((True, sums)),
                (
                    "(False, { Sum[i] : 0 <= i < 8; "
                    "x[i] : (i) mod 2 = 0 and 0 <= i < 8 })"
                ),
                repr(costs),
                repr(best),
            ],
        )


class Code(Course):
    def test_results(self):
        v, results = run("12_code.py")

        def sized(order):
            """Check loops with a parameter for several sizes."""

            def check(shown):
                for n in range(6):
                    runs(order(n))(shown.replace("$N", str(n)))

            return check

        def optional(shown):
            general, known = shown.split("\n\n")
            self.assertIn("for x0 in [0, 3] if $N >= 5:", general)
            runs([(name, i) for name in "AB" for i in range(4)])(known)

        def blocks(shown):
            for n in (0, 1, 7, 8, 9, 16, 27):
                runs([("A", i) for i in range(n)])(shown.replace("$N", str(n)))

        def both(n):
            return [(x, i) for i in range(n) for x in "AB" if x == "A" or i >= 2]

        zeros = [("S", i) for i in range(7)]
        products = sorted(PRODUCTS, key=lambda p: (p[0] // 2, -p[1] // 2, p[0], -p[1]))
        total = [
            sum((i + 1) * (k - i + 5) for i in range(4) if k - i in range(4))
            for k in range(7)
        ]
        idle = [("Thread", [i // 4, i % 4]) for i in range(10, 12)]
        self.compare(
            results,
            [
                "([N] -> { [i] : 0 <= i < N }, [N] -> { [i,j] : j <= i < N and 0 <= j })",
                sized(lambda n: [("A", i, j) for j in range(n) for i in range(j + 1)]),
                sized(
                    lambda n: [
                        ("A", i, t - i)
                        for t in range(2 * n)
                        for i in range(n)
                        if i <= t - i < n
                    ]
                ),
                "for x0 in [0, 19] where x0 ≡ 1 (mod 3):\n    emit A[x0]",
                (
                    "for x0 in [0, 10] where x0 ≡ 0 (mod 3) ∪ [0, 10] where "
                    "x0 ≡ 0 (mod 2):\n    emit A[x0]"
                ),
                sized(both),
                sized(both),
                optional,
                sized(lambda n: [("A", i) for i in range(n)]),
                "[N] -> { [i] : -8 * i + N - 8 >= 0 and 0 <= i }",
                *[blocks] * 3,
                self.compile([("A", i, j) for i in range(4) for j in range(i, 4)]),
                repr([("A", [i, j]) for j in range(3) for i in range(j + 1)]),
                repr((True, True, idle)),
                repr({w: len({w * i % 4 for i in range(4)}) for w in (4, 5, 6)}),
                runs(zeros + [("T", *p) for p in products]),
                repr((total, total)),
            ],
        )
        self.compile(zeros + [("T", *p) for p in products])(v["tiled"].rust())

    def compile(self, order):
        """Check a Rust function by compiling and running it."""

        def check(source):
            main = 'run(&Default::default(), |n, p| println!("{n} {p:?}")).unwrap();'
            with TemporaryDirectory() as directory:
                path = Path(directory) / "main.rs"
                path.write_text(f"{source}\nfn main() {{ {main} }}\n")
                program = path.with_suffix("")
                command = ["rustc", "--edition=2024", "-o", program, path]
                subprocess.run(command, check=True, capture_output=True)
                shown = subprocess.run(
                    [program], check=True, capture_output=True, text=True
                ).stdout
            self.assertEqual(
                shown.splitlines(), [f"{name} {list(p)}" for name, *p in order]
            )

        return check


class Costs(Course):
    """Measure each schedule with a list of live values, and simulate the pipeline."""

    def peak(self, order, readers):
        """Count 8 bytes for each value from its computation to its last reader."""
        step = {x: n for n, x in enumerate(order)}
        ends = {x: max(step[r] for r in found) for x, found in readers.items()}
        live = lambda n: sum(step[x] <= n <= ends[x] for x in readers)
        return 8 * max(map(live, range(len(order))))

    def makespan(self, buffers, loads):
        """Start each load as soon as a disk and the buffer of block i - buffers are free."""
        disks, processor, done = [0] * loads, 0, []
        for block in range(8):
            free = done[block - buffers] if block >= buffers else 0
            disk = disks.index(min(disks))
            disks[disk] = max(disks[disk], free) + 4
            processor = max(processor, disks[disk]) + 2
            done.append(processor)
        return processor

    def test_results(self):
        _, results = run("13_costs.py")
        zeros = [("S", k) for k in range(7)]
        products = [("T", *p) for p in sorted(PRODUCTS)]
        sends = [("E", k) for k in range(7)]
        updates = [
            [x for x in [*zeros, *products, *sends] if sum(x[1:]) == k]
            for k in range(7)
        ]
        readers = {a: [b] for cell in updates for a, b in pairwise(cell)}
        costs = {
            "at the end": self.peak(zeros + products + sends, readers),
            "by diagonal": self.peak([x for cell in updates for x in cell], readers),
        }
        excess = lambda budget: {n: str(max(0, c - budget)) for n, c in costs.items()}
        times = [{k: self.makespan(k, loads) for k in range(1, 6)} for loads in (2, 1)]
        frontier = len(set(times[0].values()))
        apart = [(n, i) for n in "WU" for i in range(4)]
        fused = [(n, i) for i in range(4) for n in "WU"]
        uses = {("W", i): [("U", i)] for i in range(4)}
        self.compare(
            results,
            [
                repr(("by diagonal", {n: [str(c)] for n, c in costs.items()})),
                repr(("by diagonal", excess(32))),
                repr((None, excess(15))),
                repr(times[0]),
                {"filled": frontier, "open": 5 - frontier},
                repr(times[1]),
                repr(([str(self.peak(apart, uses))], [str(self.peak(fused, uses))])),
                runs(fused),
                repr((None, [str(self.peak(apart[:4] + apart[:3:-1], uses))])),
                "True",
                "data requires P[0] before L[0] at {}",
            ],
        )


class Website(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.course = course()

    def test_chapters(self):
        files = {path.stem for path in HERE.glob("[0-9][0-9]_*.py")}
        self.assertEqual(files, {filename(n + 1) for n in range(len(CHAPTERS))})
        for number, (_, title) in enumerate(CHAPTERS, 1):
            source = (HERE / f"{filename(number)}.py").read_text()
            self.assertIn(f"# {number}. {title}\n", source)
            self.assertIn(f"navigation({number})", source)

    def test_every_earlier_lesson_has_one_new_home(self):
        homes = {
            name[3:]: chapter["slug"]
            for chapter in self.course["chapters"]
            for name in chapter["replaces"]
        }
        numbers = [name for c in self.course["chapters"] for name in c["replaces"]]
        self.assertEqual(sorted(int(name[:2]) for name in numbers), list(range(1, 77)))
        for slug, _ in CHAPTERS:
            self.assertEqual(homes.get(slug, slug), slug)

    def test_the_visible_code_and_every_exercise_run(self):
        for chapter in self.course["chapters"]:
            page = BeautifulSoup(chapter["body"], "html5lib")
            self.assertEqual(
                len(page.select("[data-exercise]")), len(chapter["exercises"])
            )
            for solution in page.select("details"):
                self.assertFalse(solution.select("ol"), "an answer became a list")
                solution.decompose()
            visible = [code.get_text() for code in page.select("pre.python")]
            execute("\n\n".join(visible))
            for number, source in enumerate(chapter["exercises"]):
                with self.subTest(chapter=chapter["slug"], exercise=number):
                    execute(source)

    def test_a_chapter_title_is_a_link(self):
        titles = {title for _, title in CHAPTERS}
        for chapter in self.course["chapters"]:
            for name in BeautifulSoup(chapter["body"], "html5lib").select("em"):
                self.assertNotIn(" ".join(name.get_text().split()), titles)

    def test_a_syntax_error_names_the_program(self):
        with self.assertRaises(SyntaxError) as caught:
            execute("x = (")
        self.assertEqual(caught.exception.filename, "playground.py")

    def test_programs(self):
        programs = {program["id"]: program for program in self.course["programs"]}
        self.assertIn(DEFAULT_PROGRAM, programs)
        for name, program in programs.items():
            with self.subTest(program=name):
                result = execute(program["code"])
                self.assertTrue(result["text"] or result["figures"])

    def test_a_final_expression_is_shown(self):
        self.assertEqual(execute("x = 2\nx + 1")["text"], "3\n")
        self.assertEqual(execute("print(1)")["text"], "1\n")
        points = 'ic.Set("{ A[0] }").plot()'
        self.assertEqual(len(execute(points)["figures"]), 1)
        self.assertEqual(len(execute(f"show({points})")["figures"]), 1)


if __name__ == "__main__":
    unittest.main()
