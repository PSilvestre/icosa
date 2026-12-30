"""Run the notebooks and compare every result and plot with plain Python loops."""

import html
import re
import runpy
import unittest
from itertools import chain, product
from math import ceil, floor
from pathlib import Path

import icosa as ic

HERE = Path(__file__).parent
TEXT = r'<pre class="result.*?>(?P<text>.*?)</pre>'
PLOT = r"<svg(?P<plot>.*?)</svg>"
PRODUCTS = set(product(range(4), repeat=2))


def drawn(svg):
    """Return the points of a plot and its arrows as pairs of points."""

    def points(pattern):
        for match in re.findall(pattern, svg):
            ends = zip(match[::2], match[1::2])
            yield tuple(
                (name, *map(int, filter(None, p.split(",")))) for name, p in ends
            )

    point = r"(\w+)\[([-\d,]*)\]"
    found = {p for (p,) in points(f'aria-label="{point}"')}
    found |= set(points(f"<title>{point} → {point}</title>"))
    if not found:
        raise ValueError("a plot without named points or arrows needs its own check")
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
        source = re.sub(
            r"in (\[.*\]):",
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
        exec(source, scope)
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
                    [x for i in four for x in [("S", i), *(("T", i, j) for j in four)]]
                ),
                runs([("S", 3 - i) for i in four] + second),
                "[('A', [2]), ('B', [1]), ('Z', [3])]",
                repr([("S", [3]), *(("T", [i, 3 - i]) for i in four)]),
                repr([("P", [i]) for i in range(8) if i in range(4, 12)]),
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


if __name__ == "__main__":
    unittest.main()
