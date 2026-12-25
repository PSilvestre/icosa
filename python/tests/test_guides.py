import json
import re
import unittest
from pathlib import Path


def run_example(source, name, namespace):
    exec(compile(source, name, "exec"), namespace)  # noqa: S102


class GuideTests(unittest.TestCase):
    def test_notebook(self):
        path = Path(__file__).resolve().parents[1] / "tour.ipynb"
        namespace = {}
        for cell in json.loads(path.read_text())["cells"]:
            if cell["cell_type"] == "code":
                source = "".join(cell["source"])
                run_example(source, cell["id"], namespace)

    def test_examples(self):
        guide = Path(__file__).resolve().parents[1] / "README.md"
        text = guide.read_text()
        examples = re.findall(r"^```python\n(.*?)^```", text, re.MULTILINE | re.DOTALL)
        self.assertTrue(examples)
        for index, source in enumerate(examples, 1):
            with self.subTest(example=index):
                run_example(source, str(guide), {})
