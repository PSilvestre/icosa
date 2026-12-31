import json
import os
import re
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]


def run_example(source, name, namespace):
    exec(compile(source, name, "exec"), namespace)


def examples(path):
    text = path.read_text()
    return re.findall(r"^```python\n(.*?)^```", text, re.MULTILINE | re.DOTALL)


class GuideTests(unittest.TestCase):
    def setUp(self):
        # Examples read files of the repository and write their own to the current directory.
        directory = TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.addCleanup(os.chdir, Path.cwd())
        os.chdir(directory.name)
        Path("planning").symlink_to(ROOT / "planning")

    def test_notebook(self):
        namespace = {}
        for cell in json.loads((ROOT / "python/tour.ipynb").read_text())["cells"]:
            if cell["cell_type"] == "code":
                run_example("".join(cell["source"]), cell["id"], namespace)

    def test_readme_examples_stand_alone(self):
        guide = ROOT / "python/README.md"
        sources = examples(guide)
        self.assertTrue(sources)
        for index, source in enumerate(sources, 1):
            with self.subTest(example=index):
                run_example(source, str(guide), {})

    def test_examples_of_a_page_build_on_each_other(self):
        for name in ("loops", "objectives", "plotting", "scheduling"):
            guide = ROOT / f"docs/{name}.md"
            sources = examples(guide)
            self.assertTrue(sources)
            namespace = {}
            for index, source in enumerate(sources, 1):
                with self.subTest(page=name, example=index):
                    run_example(source, str(guide), namespace)


if __name__ == "__main__":
    unittest.main()
