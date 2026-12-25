from fractions import Fraction
import unittest

from icosa import Accesses, Bound, Edit, QuasiFold, QuasiPolynomial as Q, Relation, Rewrite, Set
from icosa import Problem, Schedule, Violation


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
        initial = Bound(facts.problem().solve(), facts)
        split = Edit.split([Set("{S[0]}"), Set("{S[1]}")], unordered=True)
        tree = initial.rewrite([Rewrite.group(split)])
        root, first, second = tree.schedule.groups()
        self.assertEqual((root.branch, first.path, second.path), ("set", (0,), (1,)))
        self.assertEqual(first.filter, Set("{S[0]}"))
        self.assertEqual(root.filter, domain)
        level_map, branches, _, unordered = first.entries[0]
        self.assertEqual(level_map.domain(), first.filter)
        self.assertTrue(unordered[branches[0]])
        changed = tree.rewrite([Rewrite.branch([], False), Rewrite.reorder([], [1, 0])])
        self.assertTrue(changed.schedule.guarantees(Relation("{S[1] -> S[0]}")))
        marked = changed.edit([Edit.mark("trace")])
        marked.effects.check(marked.schedule)
        self.assertEqual(marked.schedule.map(), changed.schedule.map())
        with self.assertRaises(ValueError):
            tree.rewrite([Rewrite.branch([], False), Rewrite.reorder([], [0, 0])])
        self.assertEqual(tree.schedule.groups()[0].branch, "set")
        self.assertTrue(tree.schedule.order().is_empty())

    def test_bound_schedules_repeat_reads_and_insert_instances(self):
        problem = Problem.parse("domain={W[];R[]}")
        old = Schedule.from_map(problem, Relation("{W[]->[0];R[]->[1]}"))
        writes, reads = Relation("{W[]->M[]}"), Relation("{R[]->M[]}")
        access = Accesses(must_writes=writes, reads=reads)
        bound = Bound(old, access.analyze(problem.domain, old.times))
        twice = Relation("{W[]->W[];C[i]->R[]:0<=i<2}")
        copies = Schedule.from_map(
            Problem(twice.domain(), []), Relation("{W[]->[0];C[i]->[i+1]:0<=i<2}")
        )
        repeated = Accesses(
            must_writes=twice.then(writes), reads=twice.then(reads)
        ).analyze(twice.domain(), copies.times)
        expanded = bound.expand(copies, twice, repeated)
        needed = Relation("{W[]->C[i]:0<=i<2}")
        self.assertTrue(expanded.schedule.guarantees(needed))
        # The file keeps the orders of the facts as rules.
        saved = Schedule.from_json(expanded.schedule.to_json())
        self.assertTrue(needed <= Relation.union_all([rule.pairs for rule in saved.problem.rules]))
        reverse = Relation("{W[]->[0];C[i]->[-1-i]:0<=i<2}")
        early = Schedule.from_map(Problem(twice.domain(), []), reverse)
        with self.assertRaises(Violation):
            bound.expand(early, twice, repeated)
