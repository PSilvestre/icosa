import unittest

from icosa import Accesses, Edit, Problem, Relation, Rule, Set, Times


class AccessAnalysis(unittest.TestCase):
    def test_wavefront_from_the_original_row_scan(self):
        domain = Set("[N] -> { S[i,j] : 0 <= i <= j < N }")
        row_scan = Relation("[N] -> { S[i,j] -> [-i,j] : 0 <= i <= j < N }")
        accesses = Accesses(
            reads=Relation(
                "[N] -> { S[i,j] -> M[i+1,j] : 0 <= i < j < N; "
                "S[i,j] -> M[i,j-1] : 0 <= i < j < N }"
            ),
            must_writes=Relation("[N] -> { S[i,j] -> M[i,j] : 0 <= i <= j < N }"),
            exit=Set("[N] -> { M[i,j] : 0 <= i <= j < N }"),
        )
        facts = accesses.analyze(domain, Times(row_scan))
        align = Rule.align("wave", Relation("{ S[i,j] -> S[i+1,j+1] }"))
        result = facts.problem([align]).solve()
        marked = result.edit([Edit.mark("ranges")])
        facts.check(marked)
        self.assertEqual(accesses.analyze(domain, marked.times).must, facts.must)
        self.assertEqual(result.map(), marked.map())
        values = [3, 1, 8, 2, 5, 7, 9, 4]
        table = {}
        pairs = marked.map().pairs({"N": len(values)})
        for (_, (i, j)), (_, stamp) in sorted(pairs, key=lambda pair: pair[1][1]):
            self.assertEqual(stamp[0], j - i)
            table[i, j] = values[i] if i == j else max(table[i + 1, j], table[i, j - 1])
            self.assertEqual(table[i, j], max(values[i : j + 1]))
        self.assertEqual(len(table), 36)

    def test_sibling_order_is_optional(self):
        domain = Set("{ S[0]; S[1] }")
        facts = Accesses().analyze_order(domain, Relation("{ S[0] -> S[1] }"))
        solved = facts.problem().solve()
        split = Edit.split([Set("{S[0]}"), Set("{S[1]}")], unordered=True)
        changed = solved.edit([split])
        self.assertFalse(changed.guarantees(Relation("{S[0] -> S[1]}")))
        self.assertEqual({tuple(band.path) for band in changed.bands()}, {(0,), (1,)})
        self.assertTrue(changed.order().is_empty())
        self.assertEqual(len(changed.map().pairs()), 2)

    def test_edits_act_on_the_path_of_a_statement(self):
        domain = Set("{ A[i] : 0 <= i < 6; B[i] : 0 <= i < 6 }")
        solved = Problem(domain, Relation("{ A[i] -> B[i] }")).solve()
        split = Edit.split([Set("{ A[i] : 0 <= i < 6 }"), Set("{ B[i] : 0 <= i < 6 }")])
        halves = solved.edit([split])
        self.assertEqual([halves.path(name) for name in "AB"], [[0], [1]])
        tiled = halves.edit([Edit.tile([2], path=halves.path("B"))])
        self.assertTrue(tiled.guarantees(Relation("{ A[5] -> B[0]; B[1] -> B[2] }")))
        with self.assertRaises(ValueError):
            tiled.path("C")
