import unittest
from xml.etree import ElementTree

import icosa as ic


class InteractiveQueries(unittest.TestCase):
    def test_keywords_keep_mapping_semantics_and_reserved_names(self):
        points = ic.Set("[N,M] -> { A[i,j] : 0<=i<N and 0<=j<M }")
        rows = points.bind({"M": 3, "unused": 7})
        self.assertEqual(points.count({"M": 3}, N=2), 6)
        self.assertEqual(rows.points(N=2), rows.points({"N": 2}))
        self.assertEqual(rows.sum(0, N=2), 3)
        self.assertEqual(rows.bounds(0)(N=2), (0, 1))
        self.assertEqual(rows.histogram(1, N=2), rows.histogram(1, {"N": 2}))
        self.assertEqual(rows.bind(N=2), points.bind(N=2, M=3))
        self.assertEqual(rows.cardinality()(N=4), 12)
        with self.assertRaisesRegex(TypeError, "twice"):
            rows.bind({"N": 1}, N=1)
        with self.assertRaisesRegex(TypeError, "unknown parameter"):
            rows.bind(n=1)
        limit = ic.Set("[limit] -> { A[i] : 0<=i<limit }")
        self.assertEqual(len(limit.points({"limit": 4}, limit=4)), 4)

    def test_truth_and_image_follow_algebra(self):
        reads = ic.Relation("[N] -> { A[i] -> B[i%3] : 0<=i<N }")
        selected = ic.Set("{ A[0]; A[3] }")
        self.assertEqual(reads[selected], reads.image(selected))
        self.assertEqual(reads.T.T, reads)
        self.assertEqual(reads.T[reads[selected]], reads.preimage(reads[selected]))
        self.assertEqual(reads.pairs(N=7), reads.bind(N=7).pairs())
        self.assertTrue(reads)
        with self.assertRaises(TypeError):
            iter(reads)
        self.assertFalse(reads.bind(N=0))
        self.assertFalse(selected - selected)
        self.assertTrue(selected)

    def test_batch_results_preserve_order_and_failures(self):
        domain = ic.Set("[N] -> { A[i] : 0<=i<N }")
        bindings = [{"N": i} for i in [3, 0, 2, 3, 2**80]]
        sizes = [domain.count(row) for row in bindings]
        self.assertEqual(domain.count_many(bindings), sizes)
        self.assertEqual(domain.cardinality().evaluate_many(bindings), sizes)
        shift = ic.Relation("{ A[i] -> A[i+1] }")
        pieces = [domain.bind(row) for row in bindings]
        self.assertEqual(shift.image_many(pieces), [shift[x] for x in pieces])
        self.assertEqual(shift.image_many([]), [])
        with self.assertRaises(ValueError):
            domain.count_many([bindings[0], {}])
        with self.assertRaises(ic.BudgetExceeded):
            ic.Request(limit=0).run(lambda: domain.count_many(bindings))

    def test_pretty_text_preserves_integer_constraints(self):
        domain = ic.Set("[N]->{ A[t]: 0 <= t < N }")
        self.assertIn("0 <= i < N", repr(domain))
        for obj in [
            domain,
            ic.Set("[i,j]->{ B[x,y]: x < i and y >= j and 3*x <= y }"),
            ic.Set("{ A[x]: x%3!=0 and x!=-1; X[]: false }"),
            ic.Relation("{ A[i,j] -> B[i%3,j+1] : 0<=j<=i<8 }"),
            ic.Relation("{ A[i] -> B[j] : 2*i <= j and i!=j }"),
        ]:
            self.assertEqual(type(obj)(repr(obj)), obj)
            self.assertEqual(type(obj)(str(obj)), obj)

    def test_notebook_views_are_bounded_and_escape_names(self):
        points = ic.Set("{ A[i,j]: 0<=i<=j<4 }")
        pairs = ic.Relation("{ A[i] -> B[i%2]: 0<=i<4 }")
        for value in (points, pairs):
            html = value._repr_html_()
            ElementTree.fromstring(html)
            self.assertIn("<svg", html)
            self.assertEqual(ic.Request().run(value._repr_html_), html)
            with self.assertRaises(ic.BudgetExceeded):
                ic.Request(limit=0).run(value._repr_html_)
        for text in ("{ A[i] }", "[N]->{ A[N] }", "{ A[i]: 0<=i<100000 }"):
            self.assertNotIn("<svg", ic.Set(text)._repr_html_())
        a = ic.Space("<script>&")
        view = a[1].where()._repr_html_()
        self.assertNotIn("<script>", view)
        self.assertIn("&lt;script&gt;&amp;", view)
