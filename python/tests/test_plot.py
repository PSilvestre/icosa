from itertools import count, repeat
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from xml.etree import ElementTree

import icosa as ic


class PlotTest(TestCase):
    def test_notebook_and_exports(self):
        domain = ic.Set("{ A[i] : 0<=i<3 }")
        view = domain.plot()
        self.assertIsInstance(view, ic.Figure)
        self.assertIn(view.svg(), domain._repr_html_())
        self.assertEqual(view.svg(), view._repr_html_())
        ElementTree.fromstring(view.svg())
        self.assertIn('<iframe sandbox="allow-scripts"', view.interactive()._repr_html_())
        self.assertTrue(view.png().startswith(b"\x89PNG"))
        self.assertTrue(view.pdf().startswith(b"%PDF"))
        with TemporaryDirectory() as directory:
            for ext, text in (("svg", view.svg()), ("html", view.html())):
                path = Path(directory) / f"view.{ext}"
                view.save(path)
                self.assertEqual(path.read_text(), text)

    def test_lattice_outline_encloses_points_and_has_no_internal_edges(self):
        svg = ic.Set("{ A[i,j] : 0<=i<3 and 0<=j<3 }").plot().svg()
        image = ElementTree.fromstring(svg)
        points = image.iterfind(".//{*}g[@data-key]/{*}circle")
        rows = [float(dot.attrib["cy"]) for dot in points]
        self.assertEqual(len(rows), 9)
        edges = [
            float(line.attrib["y1"])
            for line in image.iterfind(".//{*}line")
            if line.get("stroke") == "#666" and line.get("y1") == line.get("y2")
        ]
        self.assertEqual(len(edges), 6)
        self.assertEqual(sum(y < min(rows) for y in edges), 3)
        self.assertEqual(sum(y > max(rows) for y in edges), 3)

    def test_arrows_connect_the_points_of_one_space(self):
        grid = ic.Set("[N] -> { A[i,j] : 0<=i,j<N }")
        diagonal = ic.Relation("{ A[i,j] -> A[i+1,j-1] }").restrict(grid, grid)
        image = ElementTree.fromstring(grid.plot(N=3, arrows={"flow": diagonal}).svg())
        self.assertEqual(len(image.findall(".//{*}g[@data-key]")), 9)
        self.assertEqual(len(image.findall(".//{*}g[@data-from]")), 4)
        with self.assertRaisesRegex(ValueError, "itself"):
            grid.plot(N=3, arrows={"same": grid.identity()})
        with self.assertRaises(TypeError):
            grid.plot(N=3, arrows={"flow": "{ A[0,0] -> A[1,0] }"})

    def test_linked_scoped_views(self):
        domain = ic.Set("{ A[i] : 0<=i<3 }")
        reads = ic.Relation("{ A[i] -> A[i-1] }")
        schedule = ic.Problem(domain, reads).solve()
        self.assertIn("3 pairs", reads.plot(domain=domain).svg())
        linked = ic.plot(domain, reads, schedule)
        self.assertIn("3 pairs", linked.svg())
        self.assertIn("Checked execution", linked.svg())
        with self.assertRaises(ValueError):
            ic.plot(domain, reads, domain)
        self.assertIn("3 pairs", ic.plot(domain, domain, reads, domain=domain).svg())
        demand = ic.Demand(domain, reads).solve(ic.Set("{ A[1] }"))
        self.assertIn("eliminated", demand.plot(domain=domain).svg())
        self.assertIn("eliminated", ic.plot(domain, demand).svg())

    def test_same_event_pair_can_carry_three_dependences(self):
        access = ic.Accesses(
            must_writes=ic.Relation("{ A[] -> X[]; B[] -> Y[]; A[] -> Z[]; B[] -> Z[] }"),
            reads=ic.Relation("{ B[] -> X[]; A[] -> Y[] }"),
        )
        order = ic.Relation("{ A[] -> [0]; B[] -> [1] }")
        facts = access.analyze(order.domain(), ic.Times(order))
        svg = facts.plot(limit=3).svg()
        self.assertEqual(svg.count("A[] → B[]"), 3)
        self.assertIn("Output (WAW)", ic.plot(facts, order).svg())
        with self.assertRaises(ic.Limit):
            facts.plot(limit=2)
        edges = ElementTree.fromstring(svg).findall(".//{*}g[@data-from]")
        labels = {edge.findtext("{*}text") for edge in edges}
        self.assertEqual(labels, {"Flow (RAW)", "Anti (WAR)", "Output (WAW)"})
        lines = [edge.find(".//{*}line") for edge in edges]
        self.assertEqual(len({line.get("stroke") for line in lines}), 3)
        self.assertEqual(len({line.get("stroke-dasharray") for line in lines}), 3)

    def test_checked_memory_and_conflicts(self):
        problem = ic.Problem.parse("domain={P[]; Q[]}\nread={P[]->Q[]}")
        schedule = problem.solve()
        buffers = {"P": (64, ["read"])}
        checked = schedule.instantiate()
        memory = checked.memory(buffers)
        self.assertEqual(checked.plot().svg(), schedule.plot().svg())
        self.assertIn("64 B", memory.plot().svg())
        with self.assertRaises(ValueError):
            ic.plot(checked, sweep={"N": [1, 2]})
        self.assertEqual(schedule.plot(memory=buffers).svg(), ic.plot(checked, memory).svg())
        cycle = ic.Problem.parse("domain={P[]}\nback={P[]->P[]}")
        self.assertIn("back", cycle.plot(conflicts=True).svg())
        self.assertIn("back", cycle.diagnose_cycle().plot().svg())

    def test_wavefronts_share_one_group_per_dependency_level(self):
        problem = ic.Problem.parse(
            "domain={P[0]; P[1]; Q[]; R[]}\n"
            "join={P[i]->Q[]}\nfinish={Q[]->R[]}"
        )
        waves = problem.wavefronts()
        self.assertEqual([len(step) for step in waves.steps], [2, 1, 1])
        self.assertIn("Parallel", waves.plot().svg())
        self.assertEqual(waves.memory({"P": (8, ["join"])}).peak_bytes, 16)

    def test_large_implicit_preview_stays_compact(self):
        spaces = ic.Set("{ " + "; ".join(f"S{i}[]" for i in range(64)) + " }")
        self.assertNotIn("<svg", spaces._repr_html_())
        self.assertIn("S63", spaces.plot().svg())

    def test_memory_sweep_recomputes_each_frame(self):
        problem = ic.Problem.parse(
            "domain=[N]->{P[i]:0<=i<N;Q[]}\nread={P[i]->Q[]}"
        )
        buffers = {"P": (1 << 20, ["read"])}
        figure = ic.plot(problem, problem.solve(), memory=buffers, sweep={"N": [1, 3]})
        self.assertIn("Peak live 1 MiB", figure.svg())
        self.assertIn("Peak live 3 MiB", figure.html())
        with self.assertRaises(ValueError):
            ic.plot(problem, memory=buffers)

    def test_sweep_and_request(self):
        domain = ic.Set("[N,M] -> { A[i] : M<=i<N }")
        request = ic.Request()
        view = request.run(
            lambda: ic.plot(domain, params={"M": 0}, sweep={"N": range(1, 4)})
        )
        self.assertIn("N = 1", view.svg())
        self.assertNotIn("N = 3", view.svg())
        self.assertIn("N = 3", view.html())
        self.assertIn("<iframe", view._repr_html_())
        self.assertGreater(request.stats["total"], 0)
        with self.assertRaises(ic.Limit):
            ic.Request(limit=0).run(lambda: domain.plot({"N": 2, "M": 0}))
        with self.assertRaises(ValueError):
            domain.plot({"N": 2, "M": 0}, sweep={"N": [1, 2]})

    def test_frontier_connects_only_nondominated_samples(self):
        samples = [(2, 8), (3, 5), (4, 6), (3, 5)]
        image = ElementTree.fromstring(ic.tradeoffs(samples).svg())
        markers = image.findall(".//{*}circle")
        self.assertEqual(len(markers), 3)
        path = image.find(".//{*}polyline").get("points").split()
        self.assertEqual(path, [f"{p.get('cx')},{p.get('cy')}" for p in markers[:2]])
        self.assertEqual(markers[-1].get("fill"), "none")

    def test_charts_and_bounds(self):
        self.assertIn("cells", ic.curve(((n, n*n) for n in range(4)), label="cells").svg())
        self.assertIn("bytes", ic.tradeoffs([(2, 8), (3, 5)], y_label="bytes").svg())
        domain = ic.Set("[N] -> { A[i] : 0<=i<N }")
        for sweep in ({}, {"N": []}, {"N": count()}, {"N": [1, 1]}, {"N": [1], "M": [2]}):
            with self.assertRaises(ValueError):
                domain.plot(sweep=sweep)
        with self.assertRaises(ValueError):
            ic.tradeoffs(repeat((1, 2)))
        with self.assertRaises(ValueError):
            ic.plot(domain, limit=513)
        with self.assertRaises(ValueError):
            ic.plot()
