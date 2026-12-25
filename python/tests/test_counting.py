import unittest

from icosa import Relation, Set


class Counting(unittest.TestCase):
    def test_wrap_counts_distinct_pairs_and_preserves_endpoints(self):
        edges = Relation(
            "[N] -> { G[i] -> A[i] : 0<=i<N; G[i] -> B[i] : 0<=i<N; G[0] -> A[0] : N>0 }"
        )
        pairs = edges.wrap()
        self.assertEqual(pairs.cardinality()(N=10**12), 2 * 10**12)
        self.assertEqual(pairs.unwrap(), edges)
        first = pairs.fix(0, 0).unwrap()
        self.assertEqual(first.bind(N=3), Relation("{G[0]->A[0]; G[0]->B[0]}"))
        self.assertTrue(first.bind(N=0).is_empty())
        with self.assertRaises(ValueError):
            Set("{G[0,0]}").unwrap()

    def test_grouped_fibers_distinguish_names_and_arities(self):
        uses = Relation(
            "[N] -> { A[i] -> P[j] : 0<=j<i<N; A[i] -> Q[] : 0<=i<N; "
            "B[i] -> P[i] : 0<=i<N; A[] -> Q[] }"
        )
        groups = uses.by_source()
        self.assertEqual(set(groups), {("A", 0), ("A", 1), ("B", 1)})
        self.assertEqual(Relation.union_all(list(groups.values())), uses)
        self.assertEqual(groups["A", 1].fibers(["k"]).cardinality()(N=6, k=3), 4)
        self.assertEqual(groups["B", 1].fibers(["k"]).cardinality()(N=6, k=3), 1)
        self.assertEqual(groups["A", 0].fibers([]).count(N=6), 1)
        with self.assertRaisesRegex(ValueError, "share a name and arity"):
            Relation("{ [A[] -> B[]] -> X[]; [C[] -> D[]] -> X[] }").by_source()

    def test_projected_weights_count_each_visible_value_once(self):
        domain = Set(
            "[N]->{T[i]:exists(x,y:x>=0 and y>=0 and i=1009*x+1013*y and i<=N)}"
        )
        count = domain.cardinality()
        weighted = domain.weighted(Relation("{T[i]->[2*i-1]}"))
        # 1009*1013 is the first value with two witnesses. Above it the
        # number of missing nonnegative integers stays at (a-1)(b-1)/2.
        gaps = 1008 * 1012 // 2
        for n in (1009 * 1013, 10**12):
            params = {"N": n}
            self.assertEqual(count(params), n + 1 - gaps)
            self.assertEqual(domain.count(params), n + 1 - gaps)
            self.assertEqual(weighted(params) - weighted({"N": n - 1}), 2 * n - 1)

    def test_interleaved_factors_share_a_parameter(self):
        domain = Set("[N]->{T[x,y,z,w]:0<=x<=z<=N and -N<=y<=w<=1}")
        count = domain.cardinality()
        mixed = domain.moment([0, 3])
        weighted = domain.weighted(Relation("{T[x,y,z,w]->[x-2*w+1]}"))
        for n in range(-1, 6):
            params = {"N": n}
            pairs = [
                (x, w)
                for z in range(n + 1)
                for x in range(z + 1)
                for y in range(-n, 2)
                for w in range(y, 2)
            ]
            self.assertEqual(count(params), len(pairs))
            self.assertEqual(mixed(params), sum(x * w for x, w in pairs))
            self.assertEqual(weighted(params), sum(x - 2 * w + 1 for x, w in pairs))
