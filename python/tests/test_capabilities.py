from fractions import Fraction
import unittest

from icosa import Accesses, Edit, QuasiFold, QuasiPolynomial as Q, Relation, Rewrite, Set


class GuardedArithmetic(unittest.TestCase):
    def test_domains_and_folds(self):
        self.assertIsNone(QuasiFold.min([]).evaluate([0]))
        domain = Set("{ A[i] : -5 <= i <= 4 }")
        x = Q.floor(domain, axes={0: 1}, divisor=2)
        half = Q.constant(domain, 1, 2)
        y = (x - half) ** 2
        self.assertEqual(y.evaluate([-3]), Fraction(25, 4))
        self.assertEqual(y.minimum(), Fraction(1, 4))
        self.assertEqual(y.maximum(), Fraction(49, 4))
        self.assertIsNone(y.evaluate([5]))
        left = x.restrict(Set("{ A[i] : i < 0 }"))
        self.assertIsNone((left + y).evaluate([2]))
        self.assertEqual((left.extend_zero(domain) * y).evaluate([2]), 0)
        right = half.restrict(Set("{ A[i] : i >= 0 }"))
        self.assertEqual(left.union(right).evaluate([0]), Fraction(1, 2))
        self.assertEqual(QuasiFold.max([left, right]).evaluate([-3]), -2)
        self.assertEqual(QuasiFold.min([x, y]).evaluate([-3]), -2)
        with self.assertRaises(ValueError):
            x.union(left)

    def test_constraint_export_obeys_request(self):
        from icosa import BudgetExceeded, Request

        s = Set("{ A[i] : 0 <= i <= 10 }")
        with self.assertRaises(BudgetExceeded):
            Request(limit=0).run(s.basic_pieces)

    def test_count_is_total(self):
        count = Set("[N] -> { A[i] : 0 <= 2i < N }").cardinality()
        q = Q.from_count(count)
        for n in (-3, 0, 5, 10):
            self.assertEqual(q.evaluate([], {"N": n}), count(N=n))
        with self.assertRaises(ValueError):
            q.evaluate([], {"K": 2})

    def test_exact_parameters_and_signatures(self):
        s = Set("[N] -> { A[i] : i <= N; B[j] : j >= N }")
        f = Q.floor(s, axes={0: 1}, params={"N": -1}, divisor=3)
        with self.assertRaises(ValueError):
            f.evaluate([1], {"N": 2})
        self.assertEqual(f.evaluate([1], {"N": 2}, space=("tuple", "A", 1)), -1)
        with self.assertRaises(ValueError):
            Q.floor(s, params={"missing": 1})


class CheckedRewrites(unittest.TestCase):
    def test_transaction_and_provenance(self):
        domain = Set("{ S[0]; S[1] }")
        facts = Accesses().analyze_order(domain, Relation("{ S[0] -> S[1] }"))
        initial = facts.problem().solve().bind_effects(facts)
        split = Edit.split([Set("{S[0]}"), Set("{S[1]}")], unordered=True)
        tree = initial.rewrite([Rewrite.legacy(split)])
        root, first, second = tree.groups()
        self.assertEqual((root.branch, first.path, second.path), ("set", (0,), (1,)))
        self.assertEqual(first.filter, Set("{S[0]}"))
        self.assertEqual(root.filter, domain)
        level_map, branches, _, unordered = first.entries[0]
        self.assertEqual(level_map.domain(), first.filter)
        self.assertTrue(unordered[branches[0]])
        changed = tree.rewrite([Rewrite.branch([], False), Rewrite.reorder([], [1, 0])])
        self.assertTrue(changed.guarantees(Relation("{S[1] -> S[0]}")))
        self.assertTrue(changed.edit([Edit.mark("trace")]).has_effects)
        with self.assertRaises(NotImplementedError):
            changed.json()
        with self.assertRaises(ValueError):
            tree.rewrite([Rewrite.branch([], False), Rewrite.reorder([], [0, 0])])
        self.assertEqual(tree.groups()[0].branch, "set")
        self.assertTrue(tree.order().is_empty())
