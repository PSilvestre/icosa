import json
import unittest
from pathlib import Path

from icosa import (
    BudgetExceeded,
    Case,
    Context,
    CycleAnalysis,
    Goals,
    Problem,
    Relation,
    Request,
    Schedule,
    Solver,
    Stalled,
    Violation,
)


def repeat(request, case):
    """Solve a case and read its band flags, which record the pairs that each level carries."""

    def solve():
        schedule = case.problem.solve(case.solver)
        return schedule, schedule.bands

    return request.run(solve)


class Cases(unittest.TestCase):
    def test_a_saved_case_repeats_the_schedule_the_work_and_the_evidence(self):
        problem = Problem.parse("domain={S[i]:0<=i<=5}\nreverse={S[i]->S[i-1]}")
        case = Case(problem)
        plain = Request()
        baseline, bands = repeat(plain, case)
        self.assertIsNone(plain.explanation)
        saved = Case.parse(case.json())
        first, second = case.request(explain=True), saved.request(explain=True, context=Context(2))
        self.assertIsNone(first.explanation)
        for request, source in [(first, case), (second, saved)]:
            schedule, flags = repeat(request, source)
            self.assertEqual(schedule.schedule_map, baseline.schedule_map)
            self.assertEqual(flags, bands)
            self.assertEqual(request.stats, plain.stats)
        self.assertEqual(saved.solve().schedule_map, baseline.schedule_map)
        report = first.explanation
        self.assertEqual(second.explanation, report)
        self.assertEqual(report["solver"], "pluto")
        self.assertEqual(report["outcome"], "checked")
        self.assertEqual(report["carried"][0]["rule"], "reverse")
        self.assertGreater(sum(a["work"] for a in report["attempts"]), 0)

    def test_auto_keeps_its_policy_within_one_request(self):
        fixture = Path(__file__).resolve().parents[2] / "tests/data/affine_retry.poly"
        problem = Problem.parse(fixture.read_text())
        with self.assertRaises(Stalled):
            problem.solve()
        goals = Goals().tie_break(["B", "A"])
        expected = problem.solve(Solver.feautrier(goals=goals)).schedule_map
        case = Case(problem, Solver.auto(goals=goals), workspace_limit=1 << 20)
        text = case.json()
        self.assertEqual(list(json.loads(text)["solver"]), ["auto"])
        saved = Case.parse(text)
        before, after = case.request(explain=True), saved.request(explain=True)
        for request, source in [(before, case), (after, saved)]:
            self.assertEqual(request.workspace_limit, 1 << 20)
            schedule, _ = repeat(request, source)
            self.assertEqual(schedule.schedule_map, expected)
        self.assertEqual(before.stats, after.stats)
        self.assertEqual(before.explanation, after.explanation)
        attempts = after.explanation["attempts"]
        self.assertEqual(attempts[0]["solver"], "pluto")
        self.assertEqual(attempts[-1]["solver"], "feautrier")

    def test_goals_ties_and_options_survive(self):
        problem = Problem.parse("""
            domain=[N]->{n9[i]:0<=i<N; R[i]:0<=i<N}
            read={n9[i]->R[i]}
            next={n9[i]->n9[i+1]}
            reuse={n9[i]~R[i]}
        """)
        goals = (
            Goals()
            .align(Relation("{n9[0]->R[0]}"))
            .lifetime({"read": 3})
            .tier({"align": 1, "reuse": 5})
            .tie_break(["R", "n9"])
        )
        affine = {"goals": goals, "budget": 12345, "fusion": "separate", "parametric": False}
        solvers = {
            "pluto": Solver.pluto(**affine, max_coefficient=5),
            "feautrier": Solver.feautrier(**affine, max_coefficient=5),
            "auto": Solver.auto(**affine, max_coefficient=5),
            "shared": Solver.shared(
                goals=goals, budget=12345, coefficients=[[1], [2]], max_offset=2
            ),
        }
        for name, solver in solvers.items():
            with self.subTest(solver=name):
                case = Case(problem, solver)
                text = case.json()
                self.assertEqual(json.loads(text)["solver"][name]["budget"], 12345)
                saved = Case.parse(text)
                before, after = case.request(), saved.request()
                expected, bands = repeat(before, case)
                actual, flags = repeat(after, saved)
                self.assertIsInstance(actual, Schedule)
                self.assertEqual(expected.schedule_map, actual.schedule_map)
                self.assertEqual(bands, flags)
                steps = expected.instantiate({"N": 4}).steps
                self.assertEqual(actual.instantiate({"N": 4}).steps, steps)
                self.assertEqual(before.stats, after.stats)

    def test_work_limit_repeats_success_and_failure(self):
        problem = Problem.parse("domain={A[i]:0<=i<4}\nnext={A[i]->A[i+1]}")
        probe = Request()
        expected = probe.run(problem.solve).schedule_map
        total = probe.stats["total"]
        enough = Case.parse(Case(problem, limit=total).json())
        self.assertEqual(enough.solve().schedule_map, expected)
        short = Case(problem, limit=total - 1)
        saved = Case.parse(short.json())
        self.assertEqual(json.loads(short.json())["limit"], total - 1)
        self.assertIsNone(json.loads(short.json())["workspace_limit"])
        with self.assertRaises(BudgetExceeded) as failed:
            saved.solve()
        self.assertEqual(failed.exception.resource, "request work")
        self.assertIsNone(failed.exception.requested_bytes)
        self.assertIsNone(failed.exception.available_bytes)
        before, after = short.request(), saved.request()
        for request in (before, after):
            with self.assertRaises(BudgetExceeded):
                request.run(problem.solve)
        self.assertEqual(before.stats, after.stats)
        self.assertEqual(after.stats["total"], total - 1)

    def test_workspace_limit_repeats_success_and_failure(self):
        problem = Problem.parse("domain={A[i,j]:0<=i<4 and 0<=j<4}\nnext={A[i,j]->A[i+1,j]}")
        solver = Solver.pluto(fusion="joint")
        probe = Request()
        expected = probe.run(lambda: problem.solve(solver)).schedule_map
        peak = probe.peak_workspace_bytes
        self.assertGreater(peak, 0)
        self.assertIsNone(probe.workspace_limit)
        enough = Case.parse(Case(problem, solver, workspace_limit=peak).json())
        self.assertEqual(enough.request().workspace_limit, peak)
        self.assertEqual(enough.solve().schedule_map, expected)
        small = Case(problem, solver, workspace_limit=0)
        saved = Case.parse(small.json())
        with self.assertRaises(BudgetExceeded) as first:
            small.solve()
        with self.assertRaises(BudgetExceeded) as second:
            saved.solve()
        self.assertEqual(second.exception.resource, "solver workspace")
        self.assertEqual(second.exception.available_bytes, 0)
        self.assertGreater(second.exception.requested_bytes, 0)
        self.assertEqual(first.exception.requested_bytes, second.exception.requested_bytes)

    def test_shared_weights_and_strict_fields(self):
        problem = Problem.parse("domain={A[0];B[0]}\nreuse={A[0]~B[0]}")
        solver = Solver.shared(goals=Goals().weigh("reuse", 1, 7))
        case = Case(problem, solver)
        data = json.loads(case.json())
        self.assertEqual(data["solver"]["shared"]["goals"]["weights"], [["reuse", 1, 7]])
        data["icosa"] = "0.0.1"
        repeated = Case.parse(json.dumps(data)).solve()
        self.assertEqual(repeated.schedule_map, case.solve().schedule_map)
        for broken in (
            {**data, "format": 3},
            {name: value for name, value in data.items() if name != "limit"},
            {**data, "solver": {"unknown": {}}},
        ):
            with self.assertRaises(ValueError):
                Case.parse(json.dumps(broken))
        weights = [["reuse", 1, 7], ["reuse", 2, 7]]
        data["solver"]["shared"]["goals"]["weights"] = weights
        with self.assertRaises(ValueError):
            Case.parse(json.dumps(data))


class StoredSchedules(unittest.TestCase):
    problem = Problem.parse("domain=[N]->{A[i]:0<=i<N; B[i]:0<=i<N}\nread={A[i]->B[i]}")

    def test_a_stored_schedule_keeps_its_times_and_bands(self):
        schedule = self.problem.solve()
        saved = Schedule.parse(schedule.json())
        self.assertEqual(saved.schedule_map, schedule.schedule_map)
        self.assertEqual(saved.bands, schedule.bands)
        self.assertEqual(saved.instantiate({"N": 3}).steps, schedule.instantiate({"N": 3}).steps)
        self.assertIn("pub fn run", saved.rust())

    def test_reading_checks_the_schedule_again(self):
        data = json.loads(self.problem.solve().json())
        data["problem"]["rules"][0]["pairs"] = str(Relation("{B[i]->A[i]}"))
        with self.assertRaises(Violation) as failure:
            Schedule.parse(json.dumps(data))
        self.assertEqual(failure.exception.rule, "read")
        data["unknown"] = None
        with self.assertRaises(ValueError):
            Schedule.parse(json.dumps(data))


class Evidence(unittest.TestCase):
    def test_explanation_retains_failures(self):
        problem = Problem.parse("domain={A[]}\nagain={A[]->A[]}")
        for solver in ("pluto", "feautrier"):
            request = Request(explain=True)
            with self.assertRaises(Stalled):
                request.run(lambda: problem.solve(solver))
            report = request.explanation
            self.assertEqual(report["outcome"], "stalled")
            self.assertEqual(report["solver"], solver)
            self.assertTrue(report["attempts"][-1]["reason"])
            limited = Request(limit=0, explain=True)
            with self.assertRaises(BudgetExceeded):
                limited.run(lambda: problem.solve(solver))
            self.assertEqual(limited.explanation["outcome"], "limit")

    def test_only_a_search_records_an_explanation(self):
        problem = Problem.parse("domain={S[i]:0<=i<=5}\nprev={S[i]->S[i-1]}")
        probe = Request(explain=True)
        self.assertIsNone(probe.run(problem.diagnose_cycle))
        self.assertIsNone(probe.explanation)
        with self.assertRaises(ValueError):
            probe.run(problem.solve)
        self.assertIsNone(probe.explanation)
        request = Request(explain=True)
        request.run(problem.solve)
        self.assertEqual(request.explanation["outcome"], "checked")

    def test_a_saved_problem_answers_independent_queries(self):
        problem = Problem.parse("domain=[N]->{A[]:N>=0}\nback=[N]->{A[]->A[]:N=1}")
        restored = Case.parse(Case(problem).json()).problem
        with self.assertRaises(Stalled):
            restored.solve()
        self.assertIsNone(restored.diagnose_cycle({"N": 0}))
        self.assertEqual(restored.diagnose_cycle({"N": 1}).rules, ["back"])

    def test_symbolic_cycle_recovers_a_binding_and_a_smaller_problem(self):
        problem = Problem.parse("""
            domain=[N,K]->{A[i]:0<=i<N; B[i]:0<=i<N}
            forward={A[i]->B[i]}
            back=[N,K]->{B[K]->A[K]:N=K+1}
        """)
        probe = Request(explain=True, context=Context(2))
        result = probe.run(lambda: problem.analyze_cycle({"K": 7}))
        self.assertIsInstance(result, CycleAnalysis)
        self.assertEqual(result.kind, "cycle")
        self.assertEqual(result.parameters, {"K": 7, "N": 8})
        self.assertIsNone(probe.explanation)
        edges = result.witnesses
        self.assertEqual(len(edges), 2)
        self.assertEqual({e.rule for e in edges}, {"forward", "back"})
        for i, edge in enumerate(edges):
            self.assertEqual(edge.parameters, result.parameters)
            self.assertEqual(edge.before, edges[i - 1].after)
            self.assertEqual(edge.before[1], [7])
        reduced = result.problem()
        assert reduced is not None
        cycle = Case.parse(Case(reduced).json()).problem.diagnose_cycle(limit=2)
        assert cycle is not None
        self.assertEqual({e.rule for e in cycle.witnesses}, {"forward", "back"})
        self.assertTrue(all(e.parameters == {} for e in cycle.witnesses))

    def test_cycle_analysis_keeps_internal_ordering_out_of_the_solve_report(self):
        problem = Problem.parse("""
            domain={Item[i]:0<=i<64; Tile[j]:0<=j<8}
            gather={Item[i]->Tile[j]:8*j<=i<8*j+8}
            resume={Tile[j]->Item[i]:8*j+8<=i<8*j+16}
            align={Tile[j] ~! Item[8*j]}
        """)
        probe = Request(explain=True, context=Context(2))
        result = probe.run(problem.analyze_cycle)
        self.assertEqual(result.kind, "acyclic")
        self.assertIsNone(probe.explanation)
        self.assertIsNone(result.problem())

    def test_symbolic_cycle_distinguishes_acyclicity_and_limits(self):
        problem = Problem.parse("domain=[N]->{A[]}\nback=[N]->{A[]->A[]:N=1}")
        clear = problem.analyze_cycle({"N": 0})
        limited = problem.analyze_cycle(budget=0)
        self.assertEqual(clear.kind, "acyclic")
        self.assertEqual(limited.kind, "inconclusive")
        for result in (clear, limited):
            self.assertIsNone(result.parameters)
            self.assertEqual(result.witnesses, [])
            self.assertIsNone(result.problem())
        with self.assertRaises(BudgetExceeded):
            Request(limit=0).run(problem.analyze_cycle)
