import json
import unittest

import icosa as ic
from quality import measure


def save(problem, solver="pluto", **limits):
    return json.loads(ic.Case(problem, solver, **limits).to_json())


class Quality(unittest.TestCase):
    def test_scoped_profile_and_parallel_rows(self):
        domain = ic.Set("[N] -> { P[i]: 0<=i<N; F[i]: 0<=i<N }")
        problem = ic.Problem(domain, ic.Relation("{ P[i] -> F[j] }"))
        near = ic.Relation("{ F[i] -> P[i] }")
        solver = ic.Solver.pluto(goals=ic.Goals().near(near))
        saved = save(problem, solver)
        profile = {
            "params": {"N": 4},
            "allocations": [{"bytes": 32, "pairs": "{ P[i] -> F[i] }"}],
        }
        report = measure(saved, storage=profile)
        bands = problem.solve(solver).bands()
        self.assertEqual(report["parallel"], [flag for band in bands for flag in band.coincident])
        self.assertEqual(report["near_pairs"], 4)
        self.assertEqual(report["mean_near_steps"], 4)
        self.assertEqual(report["peak_bytes"], 128)
        self.assertEqual(report["eager_peak_bytes"], 128)
        with self.assertRaises(ic.Limit):
            measure(saved, storage=profile, limit=8)
        profile["allocations"][0]["pairs"] = "{ P[i] -> Bad[i] }"
        with self.assertRaises(ValueError):
            measure(saved, storage=profile)

    def test_replays_explicit_workspace_limit(self):
        problem = ic.Problem.parse("domain={A[i,j]:0<=i<4 and 0<=j<4}\nnext={A[i,j]->A[i+1,j]}")
        request = ic.Request(workspace_limit=1 << 20)
        joint = ic.Solver.pluto(fusion="joint")
        request.run(lambda: problem.solve(joint))
        saved = save(problem, joint, workspace_limit=1 << 20)
        self.assertEqual(measure(saved)["peak_workspace_bytes"], request.peak_workspace_bytes)
        saved["workspace_limit"] = 0
        self.assertEqual(measure(saved)["outcome"], "Limit")

    def test_recorded_work_limit(self):
        problem = ic.Problem.parse("domain = { P[]; F[] }\nedge = { P[] -> F[] }")
        saved = save(problem)
        report = measure(saved)
        saved["limit"] = report["work"]
        self.assertEqual(measure(saved)["work"], report["work"])
        saved["limit"] = report["work"] - 1
        self.assertEqual(measure(saved)["outcome"], "Limit")
