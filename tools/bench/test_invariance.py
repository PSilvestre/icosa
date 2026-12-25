"""Keep equivalent inputs within deterministic work budgets on the installed wheel."""

import io
import json
import os
import sys
import unittest
from contextlib import redirect_stderr, redirect_stdout

from invariance import CASES, main


@unittest.skipUnless(sys.platform == "linux" and hasattr(os, "pidfd_open"), "Linux pidfds")
class Invariance(unittest.TestCase):
    def test_equivalent_inputs(self):
        output, ranking = io.StringIO(), io.StringIO()
        with redirect_stdout(output), redirect_stderr(ranking):
            status = main(["--sizes", "7", "--runs", "1", "--reverse"])
        rows = [json.loads(line) for line in output.getvalue().splitlines()]
        self.assertEqual(status, 0, ranking.getvalue())
        self.assertEqual(len(ranking.getvalue().splitlines()), len(CASES))
        for case, (_, variants) in CASES.items():
            group = [r for r in rows if r["case"] == case]
            self.assertEqual([r["variant"] for r in group], [*reversed(variants), "base"])
            for row in group:
                with self.subTest(case=case, variant=row["variant"]):
                    self.assertEqual(len(row["samples_ns"]), 1)
                    if case == "schedule":
                        self.assertLessEqual(row["work"]["total"], 1536)
                        self.assertLessEqual(row["workspace_bytes"], 4 << 20)
                    elif case == "overlap":
                        self.assertLessEqual(row["work"]["total"], 500)
