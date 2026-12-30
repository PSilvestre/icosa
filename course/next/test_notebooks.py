"""Run the notebooks and compare every result with plain Python loops."""

import html
import re
import runpy
import unittest
from itertools import product
from pathlib import Path

HERE = Path(__file__).parent


def run(name):
    """Return the notebook's variables and the text results in reading order."""
    outputs, variables = runpy.run_path(str(HERE / name))["app"].run()
    # A folded solution is stored as JSON inside an attribute, so decode it first.
    markup = "".join(getattr(output, "text", "") for output in outputs)
    for _ in range(3):
        markup = html.unescape(markup)
    results = re.findall(r'<pre class=\\?"result.*?>(.*?)</pre>', markup, re.DOTALL)
    return variables, [result.replace("\\n", "\n") for result in results]


def grid(condition, low=-9, high=16):
    return {p for p in product(range(low, high), repeat=2) if condition(*p)}


def coordinates(points):
    return {tuple(p) for _, p in points.points()}


class Sets(unittest.TestCase):
    maxDiff = None

    def test_answers(self):
        v, text = run("01_sets.py")
        triangle = grid(lambda i, j: 0 < i < j < 8)
        square = grid(lambda i, j: 4 < i < 8 and 0 < j < 4)
        window = grid(lambda i, j: 0 <= i < 8 and 0 <= j < 8)
        pictures = {
            "upward": {(i, j) for j in range(4) for i in range(j, 7 - j)},
            "diamond": grid(lambda i, j: abs(i - 3) + abs(j) <= 3),
            "sparse": {p for p in window if sum(p) not in range(0, 15, 3)},
            "fields": {p for p in window if p[0] % 4 // 2 == p[1] % 4 // 2},
            "triangle": triangle,
            "square": square,
            "window": window,
        }
        for name, points in pictures.items():
            with self.subTest(name):
                self.assertEqual(coordinates(v[name]), points)
        self.assertFalse(triangle & square)
        self.assertEqual(
            coordinates(v["window"] - v["inner"]),
            {p for p in window if 0 in p or 7 in p},
        )
        for n in range(-2, 5):
            small, large = (grid(lambda i, j, m=m: 0 <= i <= j < m) for m in (n, n + 1))
            self.assertEqual(coordinates(v["symbolic"].bind({"N": n})), small)
            self.assertEqual(coordinates(v["larger"].bind({"N": n})), large)
            self.assertEqual(small == large, n < 0)
        self.assertEqual(
            text,
            [
                "{ A[i,j] : 1 <= i and i + 1 <= j < 8 }",
                "3",
                "[('A', [1, 2]), ('A', [1, 3]), ('A', [2, 3])]",
                "True",
                "True",
                "{ A[i,j] : 1 <= i and i + 1 <= j < 8;\n  A[i,j] : 5 <= i < 8 and 1 <= j < 4 }",
                "(True, True)",
                "False",
                "[N] -> { A[i,j] : 0 <= i and i <= j < N }",
                "(True, [N] -> { A[i,j] : 0 <= i and N <= j < N + 1 and i <= j })",
            ],
        )


class Dependences(unittest.TestCase):
    """Replay the product with a plain list of accesses."""

    def replay(self):
        order = [("S", (i,)) for i in range(7)]
        order += [("T", p) for p in product(range(4), repeat=2)]
        last, before, flow, writers = {}, {}, {}, set()
        for name, p in order:
            cell = sum(p)
            if name == "T":
                flow[p] = last[cell]
                before[p] = list(writers & {w for w in writers if sum(w[1]) == cell})
            last[cell] = (name, p)
            writers.add((name, p))
        return flow, before, last

    def test_answers(self):
        v, text = run("04_dependences.py")
        flow, before, last = self.replay()

        def pairs(relation):
            return {
                ((a, tuple(p)), (b, tuple(q))) for (a, p), (b, q) in relation.pairs()
            }

        facts = v["facts"]
        self.assertEqual(pairs(facts.raw), {(w, ("T", r)) for r, w in flow.items()})
        self.assertEqual(
            pairs(v["flow"]),
            {(w, ("T", r)) for r, all_ in before.items() for w in all_},
        )
        self.assertTrue(facts.war.is_empty())
        self.assertEqual(
            pairs(facts.live_out), {(w, ("Z", (cell,))) for cell, w in last.items()}
        )

        def result(times):
            total = [0] * 7
            instances = [("S", (i,)) for i in range(7)]
            instances += [("T", p) for p in product(range(4), repeat=2)]
            for name, p in sorted(instances, key=lambda x: times(*x)):
                if name == "S":
                    total[p[0]] = 0
                else:
                    total[sum(p)] += (p[0] + 1) * (p[1] + 5)
            return total

        orders = {
            "schedule": lambda n, p: (n == "T", *p),
            "zeros_last": lambda n, p: (n == "S", *p),
            "swapped": lambda n, p: (n == "T", *p[::-1]),
            "j_backwards": lambda n, p: (n == "T", p[0], -p[-1]),
            "i_backwards": lambda n, p: (n == "T", -p[0], p[-1]),
        }
        broken = {
            name: {(a, b) for a, b in pairs(facts.raw) if times(*a) >= times(*b)}
            for name, times in orders.items()
        }
        for name, times in orders.items():
            with self.subTest(name):
                self.assertEqual(v["run"](v[name]), result(times))
                self.assertEqual(pairs(v["violated"](v[name])), broken[name])
        self.assertEqual([len(b) for b in broken.values()], [0, 7, 9, 0, 9])

        lost = [(("U", [i]), ("W", [i + 1])) for i in range(3)]
        expected = [
            "[(('P', []), ('R', []))]",
            "([(('R', []), ('Q', []))], [(('P', []), ('Q', []))])",
            None,
            repr([(w, list(p)) for w, p in sorted(before[2, 1])]),
            repr([(flow[2, 1][0], list(flow[2, 1][1]))]),
            repr([(flow[0, 3][0], list(flow[0, 3][1]))]),
            repr(result(orders["schedule"])),
            repr(result(orders["zeros_last"])),
            repr(
                [
                    ((a, list(p)), (b, list(q)))
                    for (a, p), (b, q) in sorted(broken["zeros_last"])
                ]
            ),
            "True",
            "(True, False)",
            repr(([], lost)),
            "[(('P', []), ('R', [])), (('Q', []), ('R', []))]",
            "[(('Q', []), ('R', []))]",
            "RAW requires S[0] before T[0,0] at {}",
        ]
        self.assertEqual(len(text), len(expected), text)
        for shown, answer in zip(text, expected, strict=True):
            if answer is not None:
                self.assertEqual(shown, answer)


if __name__ == "__main__":
    unittest.main()
