import json
import unittest
from pathlib import Path

import icosa


class Ranking(unittest.TestCase):
    def test_pipeline(self):
        path = Path(__file__).resolve().parents[2] / "planning/tests/data/objectives/pipeline.json"
        capture = json.loads(path.read_text())
        report = json.loads(icosa.rank(json.dumps(capture)))
        self.assertEqual(report["winner"], "overlap")
        self.assertEqual(report["candidates"][1]["scores"], ["10", "85", "0"])
        capture["storage"]["pools"][0]["capacity"] = "14"
        self.assertEqual(json.loads(icosa.rank(json.dumps(capture)))["winner"], "baseline")
        capture["tiers"] = [{"worst": {"wait": "typo"}}]
        with self.assertRaisesRegex(ValueError, "typo"):
            icosa.rank(json.dumps(capture))

    def test_optimize_and_lower(self):
        path = Path(__file__).resolve().parents[2] / "planning/tests/data/objectives/fusion.json"
        capture = json.loads(path.read_text())
        problem = icosa.Problem(icosa.Set(capture["problem"]["domain"]), dependencies=icosa.Relation(capture["problem"]["rules"][0]["pairs"]))
        report = json.loads(icosa.rank(path.read_text()))
        self.assertIsNotNone(report["winner"])
        self.assertEqual(report["best"]["scores"], ["16"])
        capture["call"]["improve"]["seed"] = report["best"]["candidate"]
        resumed = json.loads(icosa.rank(json.dumps(capture)))
        self.assertEqual(resumed["initial"]["scores"], ["16"])
        schedule = icosa.Relation(report["best"]["candidate"]["source"]["schedule_map"])
        checked = icosa.Schedule.from_map(problem, schedule)
        self.assertTrue(checked.guarantees(icosa.Relation("{ R[0] -> W[1] }")))
        self.assertTrue(checked.rust())
        reversed_map = icosa.Relation(
            "{ W[i] -> [i,1] : 0<=i<8; R[i] -> [i,0] : 0<=i<8 }"
        )
        with self.assertRaises(icosa.Violation):
            icosa.Schedule.from_map(problem, reversed_map)
