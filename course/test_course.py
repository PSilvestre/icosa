"""Run the public notebook apps and compare native traces with Icosa."""

import runpy
import subprocess
import unittest
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace

import icosa as ic
from book import render
from bs4 import BeautifulSoup
from classroom import LESSONS, ORDER, filename

HERE = Path(__file__).parent


def notebook(number):
    return runpy.run_path(str(HERE / filename(number)))["app"]


def settings(control):
    if isinstance(control.value, bool):
        return [False, True]
    if isinstance(control.value, dict):
        return [control.value]
    return range(control.start, control.stop + 1)


def compile_and_run(compiler, flags, source):
    with TemporaryDirectory() as directory:
        binary = Path(directory) / "trace"
        subprocess.run(
            [compiler, *flags, "-", "-o", binary], input=source, text=True, check=True
        )
        return subprocess.check_output([binary], text=True).splitlines()


class Course(unittest.TestCase):
    def test_farkas(self):
        app = notebook(13)
        points = [(x, y) for x in range(7) for y in range(x + 1)]
        for a, b in product(range(-4, 5), repeat=2):
            with self.subTest(a=a, b=b):
                control = SimpleNamespace(value={"coefficients": [a, b]})
                _, state = app.run(defs={"control": control})
                delays = {(x, y): 6 + a * x + b * y for x, y in points}
                u, v, w = state["weights"]
                for (x, y), delay in delays.items():
                    self.assertEqual(u * (6 - x) + v * (x - y) + w * y, delay)
                self.assertEqual(
                    {tuple(p) for _, (_, p) in state["reversals"].pairs()},
                    {p for p, d in delays.items() if d < 0},
                )
                self.assertEqual(
                    {tuple(p) for _, (_, p) in state["ties"].pairs()},
                    {p for p, d in delays.items() if d == 0},
                )

    def test_ring_buffer(self):
        app = notebook(18)
        for depth, slots in product(range(1, 5), repeat=2):
            with self.subTest(depth=depth, slots=slots):
                outputs, _ = app.run(
                    defs={
                        "control": SimpleNamespace(value=depth),
                        "capacity": SimpleNamespace(value=slots),
                    }
                )
                diagram = next(
                    o.text
                    for o in outputs
                    if "Trial allocation by slot" in getattr(o, "text", "")
                )
                self.assertEqual("×" in diagram, slots < depth)

    def test_book(self):
        with TemporaryDirectory() as output:
            directory = Path(output)
            sections = render(directory)
            for chapter in sections:
                for name in chapter["result"]["images"]:
                    self.assertIn("<svg", (directory / name).read_text())
        self.assertEqual(
            [section["lesson"] for section in sections],
            [filename(n)[:-3] for n in ORDER],
        )
        self.assertEqual(
            [int(section["number"]) for section in sections],
            list(range(1, len(ORDER) + 1)),
        )
        for chapter in sections:
            with self.subTest(section=chapter["slug"]):
                doc = BeautifulSoup(chapter["body"], "html5lib")
                self.assertIsNotNone(doc.h2)
                self.assertIsNotNone(doc.select_one(".setting"))
                self.assertIsNotNone(
                    doc.select_one("svg, .ic-figure table, [data-farkas]")
                )
                self.assertIsNone(
                    doc.select_one(
                        ".playback, [data-frame][hidden], style[data-figures]"
                    )
                )
                if chapter["slug"] in ("waves", "ranges"):
                    active = doc.select("table td.now")
                    counts = doc.select(".bars b")
                    tallest = max(int(bar.text) for bar in counts)
                    self.assertEqual(
                        len(active), 4 if chapter["slug"] == "waves" else 3
                    )
                    self.assertEqual(
                        len(active), int(doc.select_one(".bars .now").text)
                    )
                    heights = [
                        float(bar["style"].split(":")[1].removesuffix("px"))
                        for bar in counts
                    ]
                    for height, bar in zip(heights, counts, strict=True):
                        self.assertAlmostEqual(
                            height / max(heights), int(bar.text) / tallest, places=5
                        )
                if chapter["slug"] == "quasi":
                    self.assertEqual(
                        [v.text for v in doc.select("td.focus")], ["−3", "−2", "−1"]
                    )
                    self.assertIn("pixel 0", doc.select_one(".note").text)
                if chapter["slug"] == "layouts":
                    self.assertEqual(
                        [h.text for h in doc.select(".bank-case h3 span")],
                        ["4 rounds", "1 round", "2 rounds"],
                    )
                    self.assertFalse(chapter["result"]["images"])
                    self.assertEqual(
                        [
                            line.split()[-1]
                            for line in chapter["result"]["text"].splitlines()[1:]
                        ],
                        ["4", "1", "2"],
                    )
                if chapter["slug"] == "streaming":
                    batch, stream = doc.select("table.stream")
                    self.assertEqual(len(stream.select("td[colspan='2']")), 5)
                    for schedule in [batch, stream]:
                        self.assertEqual(
                            [
                                cell.text
                                for cell in schedule.select("tr:last-child td")
                                if cell.text
                            ],
                            ["13", "10", "17", "20", "29"],
                        )
                self.assertIsNone(doc.select_one("script, iframe, marimo-ui-element"))
                links = {a["data-chapter"] for a in doc.select("a[data-chapter]")}
                self.assertTrue(links)
                self.assertLessEqual(
                    links, {slug for slug, _ in LESSONS} - {chapter["slug"]}
                )
                quiz = chapter["quiz"]
                self.assertTrue(quiz["question"] and quiz["explanation"])
                self.assertIn(quiz["correct"], quiz["options"])
                if chapter["slug"] == "farkas":
                    self.assertIn(
                        "How a polyhedral scheduler uses the lemma", doc.get_text()
                    )
                    self.assertIn("Farkas multiplier", doc.get_text())
                    self.assertTrue(doc.select('[data-math="block"]'))
                    self.assertIn("6 − x", quiz["explanation"])
                result = chapter["result"]
                self.assertTrue(any(result.values()))
                if result["images"] or result.get("tree"):
                    self.assertTrue(chapter["practice"])
                if chapter["practice"]:
                    study = BeautifulSoup(chapter["practice"], "html5lib")
                    self.assertEqual(
                        study.select_one("[data-study]")["data-study"], chapter["slug"]
                    )
                    (correct,) = study.select('.choices [data-right="1"]')
                    self.assertEqual(
                        study.select_one(".solution strong").text, correct.text + "."
                    )
                    self.assertEqual(
                        len(study.select(".switch button")), len(study.select(".view"))
                    )

                if chapter["slug"] == "trees":
                    self.assertEqual(len(result["tree"]["edges"]), 2)
                if chapter["slug"] == "rewrites":
                    self.assertEqual(result["tree"]["branches"], [0])
                    self.assertEqual(result["tree"]["unordered"], [0])
                    self.assertEqual(result["tree"]["edges"], [])
                if chapter["slug"] == "extension":
                    self.assertEqual(result["tree"]["edges"], [["A[]", "S[]"]])
                if chapter["slug"] == "solvers":
                    for column in result["comparison"]:
                        self.assertEqual(len(column["times"]), 9)

    def test_practice(self):
        def solved(number):
            app = notebook(number)
            _, defaults = app.run()
            expected = defaults["expected"]
            outputs, _ = app.run(
                defs={"answer": SimpleNamespace(value=expected), "expected": expected}
            )
            frame = BeautifulSoup(outputs[-1].text, "html5lib").iframe
            return BeautifulSoup(frame["srcdoc"], "html5lib")

        bands = solved(73)
        work = ic.Set("{P[i,j]:0<=i<3 and 0<=j<4}")
        right = ic.Relation("{P[i,j]->P[i,j+1]}").restrict(work, work)
        problem = ic.Problem(work, right)
        clock = ic.Relation("{P[i,j]->[i,j]}").restrict(work)
        separate = ic.Schedule.from_map(problem, clock).rewrite(
            [ic.Rewrite.split_band([], 0, 1), ic.Rewrite.tile_band([], 1, [2])]
        )
        merged = separate.rewrite([ic.Rewrite.merge_bands([], 0)])
        orders = (
            separate.rewrite(
                [ic.Rewrite.tile_band([], 0, [2]), ic.Rewrite.tile_band([], 1, [2, 2])]
            ),
            merged.rewrite([ic.Rewrite.tile_band([], 0, [2, 2, 2])]),
        )
        for grid, schedule in zip(bands.select("table.ranks"), orders, strict=True):
            problem.check(schedule)
            times = {tuple(p): t for (_, p), (_, t) in schedule.map().pairs()}
            visits = sorted(times, key=times.get)
            for i, row in enumerate(grid.select("tbody tr")):
                self.assertEqual(
                    [int(td.text) for td in row.select("td")],
                    [i // 2] + [visits.index((i, j)) for j in range(4)],
                )

        costs = solved(30)
        reads = ic.Relation("{Y[i]->Mid[i]; Y[i]->Mid[i+1]}")
        for row in costs.select(".widths tbody tr"):
            repeats, slots, _ = row.select("td")
            for width in row.th.text.split(", "):
                w = int(width[1:])
                groups = ic.Relation(f"{{Y[i]->Tile[floor(i/{w})]:0<=i<8}}")
                need = groups.T.then(reads)
                self.assertEqual(
                    int(repeats.text), need.wrap().count() - need.range().count()
                )
                self.assertEqual(
                    int(slots.text), need.fibers(["tile"]).cardinality().maximum()
                )

    def test_diagram_controls(self):
        def display(lesson, **settings):
            defs = {
                name: SimpleNamespace(value=value) for name, value in settings.items()
            }
            outputs, _ = notebook(lesson).run(defs=defs)
            markup = "".join(getattr(output, "text", "") for output in outputs)
            return BeautifulSoup(markup, "html5lib")

        for width in (2, 3, 4):
            doc = display(10, control=width)
            if width == 4:
                self.assertIsNone(doc.select_one("table[aria-label='Tile edges']"))
                self.assertIn("fits inside T0", doc.get_text())
            else:
                self.assertIn(f"[0,{width}] → [1,{width - 1}]", doc.get_text())
                self.assertIn("T1 → T0", doc.get_text())
                self.assertIn("T1 → T1", doc.get_text())

        self.assertIn("P[0,4]", display(46, transpose=True).select_one(".note").text)
        self.assertIn(
            "tile 1 and lane 1", display(45, pixel=5).select_one(".note").text
        )
        for padding in range(4):
            doc = display(26, control=padding)
            view = BeautifulSoup(doc.select_one("iframe")["srcdoc"], "html5lib")
            panels = view.select(".bank-case")
            self.assertEqual(len(panels), 3)
            for panel, pitch in zip(panels, (4, 5, max(6, 4 + padding)), strict=True):
                addresses = panel.select(".addresses [data-round]")
                self.assertEqual(
                    [int(c.text) for c in addresses], list(range(0, 4 * pitch, pitch))
                )
                self.assertEqual(len(panel.select(".addresses .off")), 4 * (pitch - 4))
                self.assertEqual(len(panel.select(".service [data-round]")), 4)
                for cell in addresses:
                    r = int(cell["data-round"])
                    b = int(cell.text) % 4
                    target = panel.select(".service tbody tr")[r - 1].select("td")[b]
                    self.assertEqual(
                        (target.text, target["data-round"]), (cell.text, str(r))
                    )

        for left in (True, False):
            doc = display(15, control=4, left=left)
            playback = BeautifulSoup(doc.select_one("iframe")["srcdoc"], "html5lib")
            counts = [
                len(frame.select("td.now")) for frame in playback.select("[data-frame]")
            ]
            self.assertEqual(counts, [1, 2, 3, 4, 3, 2, 1] if left else [4, 4, 4, 4])

    def test_links(self):
        self.assertEqual(sorted(ORDER), list(range(1, len(LESSONS) + 1)))
        outputs, _ = notebook(0).run()
        names = {filename(i) for i in range(1, len(LESSONS) + 1)}
        self.assertEqual(
            names | {filename(0)}, {p.name for p in HERE.glob("[0-9][0-9]_*.py")}
        )
        for name in names:
            self.assertIn(f"?file={name}", outputs[-1].text)

    def test_lessons(self):
        for number, (slug, title) in enumerate(LESSONS, 1):
            with self.subTest(lesson=slug):
                app = notebook(number)
                outputs, defaults = app.run()
                self.assertTrue(
                    any(title in getattr(output, "text", "") for output in outputs)
                )
                self.assertIsNone(defaults["answer"].value)
                for value in settings(defaults["control"]):
                    with self.subTest(control=value):
                        _, state = app.run(
                            defs={"control": SimpleNamespace(value=value)}
                        )
                        options = state["answer"].options
                        self.assertGreaterEqual(len(options), 2)
                        self.assertIn(state["expected"], options.values())
                correct = defaults["expected"]
                other = next(
                    x for x in defaults["answer"].options.values() if x != correct
                )
                for choice, message in [(correct, "Correct."), (other, "Try again.")]:
                    outputs, _ = app.run(
                        defs={
                            "answer": SimpleNamespace(value=choice),
                            "expected": correct,
                        }
                    )
                    self.assertIn(message, outputs[-1].text)
                    if choice == correct:
                        following = (ORDER + [0])[ORDER.index(number) + 1]
                        self.assertIn(f"?file={filename(following)}", outputs[-1].text)

    def test_rust(self):
        _, state = notebook(23).run()
        program = (
            state["source"]
            + r"""
fn main() {
    run(&Default::default(), |name, p| {
        assert_eq!(name, "Sum");
        println!("{}", p[0]);
    }).unwrap();
}
"""
        )
        rows = compile_and_run("rustc", ["--edition=2024"], program)
        self.assertEqual(list(map(int, rows)), state["order"])

    def test_c(self):
        _, state = notebook(24).run()
        program = (
            state["source"]
            + r"""
#include <stdio.h>
void visit(int i, int j) { printf("%d %d\n", i, j); }
int main(void) { scan(visit); }
"""
        )
        rows = compile_and_run("cc", ["-x", "c", "-std=c11"], program)
        self.assertEqual(
            [tuple(map(int, row.split())) for row in rows], state["visits"]
        )

    def test_simulated_lanes(self):
        _, state = notebook(25).run()
        program = (
            """
#define __global__
struct Index { unsigned x; } blockIdx, blockDim, threadIdx;
"""
            + state["source"]
            + f"""
#include <cassert>
int main() {{
    unsigned x[16] = {{}}, out[16] = {{}};
    for (unsigned i=0; i<16; ++i) x[i] = i+1;
    blockDim.x = {state["threads"]};
    for (blockIdx.x=0; blockIdx.x<{state["blocks"]}; ++blockIdx.x)
        for (threadIdx.x=0; threadIdx.x<blockDim.x; ++threadIdx.x)
            twice(x, out);
    for (unsigned i=0; i<16; ++i)
        assert(out[i] == (i<10 ? 2*(i+1) : 0));
}}
"""
        )
        compile_and_run("c++", ["-x", "c++", "-std=c++17"], program)


if __name__ == "__main__":
    unittest.main(verbosity=2)
