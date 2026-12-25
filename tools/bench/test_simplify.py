"""Replay variant checks with the Icosa wheel and islpy."""

import json
import unittest
from copy import deepcopy

try:
    from icosa import Case, Goals, Problem, Relation, Set, Solver
    from simplify import simplify
except ModuleNotFoundError as error:
    if error.name not in {"icosa", "islpy"}:
        raise
    raise unittest.SkipTest(f"requires {error.name}") from error


class Simplify(unittest.TestCase):
    def test_scoped_equivalence_and_replay(self):
        domain = Set("[N] -> { P[i]: 0<=i<N; C[i]: 0<=i<N }")
        split = Relation("{ P[i]->C[i]: i<4; P[i]->C[i]: i>=4 }")
        problem = Problem(domain, split)
        solver = Solver.pluto(goals=Goals().near(split).tie_break(["C", "P"]))
        case = Case(problem, solver, limit=1_000_000, workspace_limit=1 << 20)
        case.solve()
        saved = json.loads(case.json())
        original = deepcopy(saved)
        variant = simplify(saved)
        self.assertEqual(saved, original)
        times = Case.parse(json.dumps(variant)).solve().schedule_map
        problem.check_order(times.lex_less_than(times))

        def rules(file):
            goals = file["solver"]["pluto"]["goals"]
            return [file["problem"]["rules"][0], goals["preferences"][0]]

        for rule in rules(variant):
            actual = Relation(rule["pairs"]).restrict(domain, domain)
            expected = split.restrict(domain, domain)
            self.assertEqual(actual, expected)
            self.assertNotEqual(str(actual), str(expected))
        for rule, source in zip(rules(variant), rules(original), strict=True):
            rule["pairs"] = source["pairs"]
        self.assertEqual(variant, original)

    def test_rejects_unknown_fields_and_endpoints(self):
        problem = Problem.parse("domain={ A[i] }\nread={ A[i]->A[i+1] }")
        saved = json.loads(Case(problem).json())
        with self.assertRaises(ValueError):
            simplify({**saved, "format": 4})
        saved["problem"]["rules"][0]["pairs"] = "{ A[i]->B[i] }"
        with self.assertRaisesRegex(ValueError, "unknown endpoint"):
            simplify(saved)
