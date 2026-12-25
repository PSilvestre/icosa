import unittest

from icosa import (
    Goals,
    Limit,
    Problem,
    Relation,
    Request,
    Rule,
    Schedule,
    Set,
    Solver,
    Violation,
)


class ScheduleInterface(unittest.TestCase):
    def test_check_result_and_external_clock_against_original_rules(self):
        domain = Set("{ A[i] : 0 <= i < 4 }")
        forward = Relation("{ A[i] -> A[i+1] }")
        problem = Problem(domain=domain, dependencies=forward)
        solved = problem.solve()
        problem.check(solved)
        problem.check(solved.map())
        reverse = Problem(domain, rules=[Rule.before("back", forward.reverse())])
        for schedule in (solved, solved.map()):
            with self.assertRaises(Violation) as violation:
                reverse.check(schedule)
            self.assertEqual(violation.exception.rule, "back")
            self.assertEqual(violation.exception.reason, "reversed")
        with self.assertRaises(Violation) as missing:
            reverse.check_order(forward - forward)
        self.assertEqual(missing.exception.reason, "unordered")
        with self.assertRaises(ValueError):
            problem.check(Relation("{ A[0] -> [0] }"))
        with self.assertRaises(TypeError):
            Problem(domain, [], dependencies=forward)
        with self.assertRaises(TypeError):
            Problem(domain)

    def test_a_map_without_loops_is_still_a_schedule(self):
        domain = Set("{ A[i] : 0 <= i < 4 }")
        problem = Problem(domain, Relation("{ A[i] -> A[i+2] }"))
        parity = Relation("{ A[i] -> [i%2,i] : 0 <= i < 4 }")
        problem.check(parity)
        schedule = Schedule.from_map(problem, parity)
        self.assertEqual(schedule.instantiate().steps[0], [("A", [0]), ("A", [2])])
        self.assertEqual(Schedule.from_json(schedule.to_json()).map(), schedule.map())
        for lower in (schedule.loops, schedule.rust):
            with self.assertRaises(NotImplementedError):
                lower()

    def test_inspect_symbolic_loops_and_row_flags(self):
        problem = Problem.parse(
            "domain=[N]->{A[i]:0<=i<N}\nnext={A[i]->A[i+1]}"
        )
        solved = problem.solve()
        (band,) = solved.bands()
        self.assertEqual((band.path, band.levels), ([], range(1)))
        self.assertEqual(band.coincident, [solved.is_parallel(0)])
        witness = solved.carried_dependence(0)
        self.assertEqual((witness.rule, witness.before[0], witness.after[0]), ("next", "A", "A"))
        self.assertEqual(repr(solved), "Schedule(spaces=1, levels=1)")
        symbolic = solved.loops()
        self.assertIn("$N", symbolic)
        self.assertIn("for ", symbolic)
        self.assertIn("emit A[", symbolic)
        self.assertNotIn("$N", solved.loops(known={"N": 4}))
        self.assertIn("emit", solved._repr_html_())
        self.assertEqual([band.coincident for band in problem.solve("shared").bands()], [[False]])
        with self.assertRaises(ValueError):
            solved.loops(split="invalid")

    def test_explain_fills_the_evidence_of_its_request(self):
        problem = Problem.parse("domain={A[i]:0<=i<4}\nnext={A[i]->A[i+1]}")
        request = Request(explain=True)
        self.assertEqual(problem.explain(request=request), request.explanation)

    def test_explanation_and_cycle_are_independent(self):
        problem = Problem.parse("domain={A[i]:0<=i<4}\nprev={A[i]->A[i-1]}")
        probe = Request(explain=True)
        probe.run(lambda: problem.solve().is_parallel(0))
        self.assertEqual(problem.explain(), probe.explanation)
        self.assertEqual(problem.explain(request=Request()), probe.explanation)
        self.assertEqual(problem.explain(request=Request(limit=0))["outcome"], "limit")
        with self.assertRaises(ValueError):
            Request().run(problem.explain)
        self.assertEqual(problem.explain("shared")["outcome"], "exhausted")
        self.assertEqual(problem.analyze_cycle().kind, "acyclic")
        with self.assertRaises(ValueError):
            problem.explain("unknown")
        with self.assertRaises(ValueError):
            problem.explain(Solver.pluto(goals=Goals().tie_break(["A", "A"])))

        cycle = Problem.parse("domain=[N]->{A[]}\nback=[N]->{A[]->A[]:N=1}")
        self.assertEqual(cycle.explain()["outcome"], "stalled")
        proof = cycle.analyze_cycle()
        self.assertEqual(proof.kind, "cycle")
        self.assertIn("back", repr(proof))
        self.assertIn("N=1", repr(proof.witnesses[0]))
        self.assertEqual(cycle.analyze_cycle({"N": 0}).kind, "acyclic")
        unknown = cycle.analyze_cycle(budget=0)
        self.assertEqual(unknown.kind, "inconclusive")
        with self.assertRaisesRegex(TypeError, "kind"):
            bool(unknown)
        with self.assertRaises(Limit):
            Request(limit=0).run(cycle.analyze_cycle)
