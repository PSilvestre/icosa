"""Exercise the trial process boundary without an Icosa wheel or Rust build."""

import json
import os
import signal
import sys
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory

from count_scale import isolated, main


@unittest.skipUnless(sys.platform == "linux" and hasattr(os, "pidfd_open"), "Linux pidfds")
class ProjectionTrials(unittest.TestCase):
    def test_limit_and_mismatch_preserve_other_trials(self):
        with TemporaryDirectory() as tmp:
            worker = Path(tmp) / "worker"
            worker.write_text(f"#!{sys.executable}\n" + """
import json, os, resource, sys
case, size, budget, mode = sys.argv[1:]
stats = dict(pid=os.getpid(), cap=resource.getrlimit(resource.RLIMIT_AS)[0])
row = dict(case=case, size=int(size), mode=mode, stats=stats, elapsed_ns=123,
           limit="work" if mode == "full" else None,
           answer="2" if case == "gap9" else "1")
print(json.dumps(row))
""")
            worker.chmod(0o700)
            output = Path(tmp) / "trials.jsonl"
            status = main([
                "--projection", str(worker), "--output", str(output), "--revision", "test",
                "--families", "gap2", "gap9", "--runs", "2", "--memory-mib", "512",
            ])
            rows = [json.loads(line) for line in output.read_text().splitlines()]
        self.assertEqual(status, 1)
        self.assertEqual(len(rows), 8)
        self.assertEqual(len({row["stats"]["pid"] for row in rows}), 8)
        for row in rows:
            self.assertEqual(row["stats"]["cap"], 512 * 1024**2)
            self.assertEqual(row["revision"], "test")
            self.assertGreater(row["peak_rss_bytes"], 0)
            if row["mode"] == "full":
                self.assertEqual(row["limit"], "work")
            elif row["case"] == "gap9":
                self.assertEqual(row["error"], "answer mismatch")
            else:
                self.assertNotIn("error", row)

    def test_exit_and_timeout_keep_diagnostics(self):
        failed = isolated([sys.executable, "-c", "import sys; sys.exit('bad input')"], 5000, 512)
        self.assertEqual(failed["exit"], 1)
        self.assertEqual(failed["stderr"], "bad input")
        self.assertIsNone(failed["limit"])
        slow = isolated([sys.executable, "-c", "import time; time.sleep(20)"], 100, 512)
        self.assertEqual(slow["exit"], -signal.SIGKILL)
        self.assertEqual(slow["limit"], "timeout")
