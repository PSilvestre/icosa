import unittest

from icosa import BudgetExceeded, Cancelled, Relation, Request, Set


class Comparisons(unittest.TestCase):
    def test_prepared_comparisons_keep_exact_semantics(self):
        for kind, a, b, c in [
            (Set, "{A[i]:0<=i<=5}", "{A[i]:0<=i<=5 and i!=2}", "{A[i]:6<=i<=9}"),
            (Relation, "{A[i]->B[i]:0<=i<=5}", "{A[i]->B[5-i]:0<=i<=5}", "{A[]->C[]}"),
        ]:
            left, other, different = [kind(x).prepare_comparison(budget=256) for x in (a, b, c)]
            self.assertEqual(left, kind(a).prepare_comparison(budget=0))
            self.assertNotEqual(left, other)
            self.assertIs(left.try_is_equal(different, budget=0), False)
            self.assertIs(left.try_is_subset(different, budget=0), False)
            self.assertEqual(other <= left, kind(b) <= kind(a))

    def test_local_allowance_does_not_hide_hard_limits(self):
        a = Set("{A[i]:0<=i<=5}").prepare_comparison(budget=0)
        b = Set("{A[i]:0<=i<=3}").prepare_comparison(budget=0)
        self.assertIsNone(a.try_is_subset(b, budget=0))
        self.assertIs(a.try_is_subset(b, budget=100), False)
        with self.assertRaises(BudgetExceeded):
            Request(limit=0).run(lambda: a.try_is_equal(b, budget=100))
        cancelled = Request()
        cancelled.cancel()
        with self.assertRaises(Cancelled):
            cancelled.run(lambda: a.try_is_equal(b, budget=0))
