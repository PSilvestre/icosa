import unittest

from icosa import (
    BudgetExceeded,
    Demand,
    Relation,
    Request,
    Reuse,
    Scope,
    Set,
    StorageAnalysis,
    Times,
)


class DemandTests(unittest.TestCase):
    def test_scoped_reads_clip_both_ends_and_reject_unknown_spaces(self):
        domain = Set("{ A[i] : 0<=i<6 }")
        scope = Scope(domain)
        reads = Relation("{ A[i] -> A[i-1] }")
        self.assertEqual(scope.restrict(reads), Relation("{ A[i] -> A[i-1] : 1<=i<6 }"))
        seeds = Set("{ A[0]; A[3]; A[6] }")
        self.assertEqual(scope.image(reads, seeds), Set("{ A[2] }"))
        graph = Demand(scope, reads)
        self.assertEqual(graph.solve(seeds).points, Set("{ A[i] : 0<=i<=3 }"))
        self.assertEqual(graph.solve(Set("{ A[1] }")).points, Set("{ A[0]; A[1] }"))
        with self.assertRaises(ValueError):
            Demand(scope, Relation("{ A[i] -> B[i] : false }"))

    def test_precision_and_local_vs_enclosing_limits(self):
        domain = Set("{ A[i]:0<=i<10; B[i]:0<=i<10; C[i]; D[i] }")
        reads = Relation("{ A[i]->A[i-1]; A[i]->B[i]:i%2=0; D[i]->D[i+1] }")
        graph = Demand(domain, reads)
        seeds = Set("{ A[3]; C[2] }")
        answer = graph.solve(seeds, budget=0)
        self.assertFalse(answer.is_exact)
        self.assertEqual([answer.status(s) for s in "ABCD"], ["unknown", "cover", "exact", "empty"])
        exact = graph.solve(seeds)
        self.assertTrue(exact.is_exact)
        self.assertTrue(exact.points <= answer.points)
        with self.assertRaises(BudgetExceeded):
            Request(limit=0).run(lambda: graph.solve(seeds))

    def test_boxing_preserves_axes_and_validation_restores_missing_sources(self):
        domain = Set("{ Y[i]: 0<=i<8; X[i]: 0<=i<8 }")
        reads = Relation("{ Y[i]->X[i] }")
        result = Demand(domain, reads).solve(Set("{ Y[1]; Y[3] }"))
        self.assertEqual(result.boxed(), Set("{ Y[i]: 1<=i<=3; X[i]: 1<=i<=3 }"))
        protected = result.boxed(protected=[("X", 0)])
        self.assertEqual(protected, Set("{ Y[i]: 1<=i<=3; X[i]: 0<=i<8 }"))
        self.assertEqual(result.validate(reads), result.points)
        extra = reads | Relation("{ Y[2]->X[7] }")
        self.assertEqual(result.validate(extra, candidates=result.boxed()), protected)
        with self.assertRaises(ValueError):
            result.boxed(protected=[("Y", 1)])
        with self.assertRaises(ValueError):
            result.validate(reads, candidates=Set("{ X[1] }"))

    def test_space_names_are_disambiguated_by_arity(self):
        domain = Set("{ A[]; A[i] : 0<=i<2 }")
        result = Demand(domain, Relation("{ A[]->A[]:false }")).solve(Set("{ A[1] }"))
        self.assertEqual(result.status(("A", 0)), "empty")
        self.assertEqual(result.status(("A", 1)), "exact")
        with self.assertRaisesRegex(ValueError, "ambiguous"):
            result.status("A")
        with self.assertRaises(ValueError):
            result.status("B")


class StorageTests(unittest.TestCase):
    def test_unordered_fork_and_missing_clock(self):
        clock = Relation("{ A[i] -> [i,0]; B[i] -> [i,1] }")
        order = Times(clock, unordered=[(1, [["A"], ["B"]])])
        tied = Relation("{ A[0] -> B[0] }")
        self.assertFalse(order.guarantees(tied))
        witness = order.counterexample(tied)
        self.assertEqual(witness.reason, "unordered")
        self.assertEqual(witness.before, ("A", [0]))
        self.assertEqual(witness.after, ("B", [0]))
        self.assertEqual(witness.parameters, {})
        self.assertIn("A[0]", repr(witness))
        self.assertIsNone(order.counterexample(Relation("{ B[0] -> A[1] }")))
        missing = order.counterexample(Relation("{ A[0] -> C[] }"))
        self.assertEqual(missing.reason, "missing_clock")

    def test_donation_owns_its_accesses_and_checks_all_obligations(self):
        ports = {
            "update": Relation("{ U[] -> Block[0] }"),
            "view": Relation("{ V[] -> Block[0] }"),
            "done": Relation("{ D[] -> Block[0] }"),
        }
        analysis = StorageAnalysis(ports, versions=Set("{ Block[0] }"))
        ports.clear()
        candidate = analysis.donation("update")
        del analysis
        self.assertIsNotNone(candidate)
        self.assertEqual(candidate.required_orders(), Relation("{ V[] -> U[]; D[] -> U[] }"))
        direct = Relation("{ V[] -> U[] }")
        self.assertEqual(candidate.required_orders(direct), Relation("{ D[] -> U[] }"))
        bad = Times(Relation("{ V[] -> [2]; D[] -> [0]; U[] -> [1] }"))
        result = candidate.check(bad)
        self.assertFalse(result)
        self.assertEqual(result.status, "conflict")
        self.assertEqual(result.witness.reason, "reversed")
        self.assertEqual(result.witness.before, ("V", []))
        partial = Times(Relation("{ V[] -> [1]; U[] -> [2] }"))
        self.assertEqual(candidate.check(partial).status, "missing_clock")
        good = Times(Relation("{ D[] -> [0]; V[] -> [1]; U[] -> [2] }"))
        self.assertTrue(candidate.check(good).safe)

    def test_normalizing_port_keys_cannot_hide_a_competing_read(self):
        class Port:
            def __index__(self):
                return 0

        read = Relation("{ V[] -> Block[0] }")
        update = Relation("{ U[] -> Block[0] }")
        with self.assertRaises((ValueError, TypeError)):
            StorageAnalysis({Port(): read, 0: update})

    def test_ports_are_distinct_even_with_identical_coordinates(self):
        read = Relation("{ U[] -> Block[0] }")
        ports = StorageAnalysis({0: read, 1: read, 2: Relation("{ V[i] -> Block[0] }")})
        self.assertIsNone(ports.donation(2))
        with self.assertRaises(ValueError):
            ports.donation(3)
        candidate = StorageAnalysis({0: read, 1: read}).donation(0)
        self.assertEqual(candidate.required_orders(), Relation("{ U[] -> U[] }"))
        with self.assertRaises(ValueError):
            StorageAnalysis({0: read}, versions=Set("{ Block[1] }"))

    def test_reuse_distinguishes_unordered_writes_conflicts_and_cleanups(self):
        writes = Set("{ W[i] : 0<=i<4 }")
        reads = Relation("{ R[i] -> W[i] : 0<=i<4 }")
        one = Relation("{ W[i] -> M[0] : 0<=i<4 }")
        two = Relation("{ W[i] -> M[i%2] : 0<=i<4 }")
        layout = Reuse(writes, one, reads)
        tied = Times(Relation("{ W[i] -> [0] }"))
        self.assertEqual(tied.check_reuse(layout).status, "unordered_writes")
        order = Times(Relation("{ W[i] -> [3i]; R[i] -> [3i+4]; F[i] -> [3i+5] }"))
        conflict = order.check_reuse(layout)
        self.assertEqual(conflict.status, "read_conflict")
        self.assertEqual(conflict.witness.before[0], "R")
        cleanup = Relation("{ F[i] -> W[i] : 0<=i<4 }")
        ring = Reuse(writes, two, reads, cleanups=[(7, cleanup), (3, cleanup)])
        accepted = order.check_reuse(ring)
        self.assertTrue(accepted)
        self.assertEqual(accepted.cleanups, [7, 3])
        self.assertTrue(order.guarantees(ring.required_orders(writes.lex_less_than(writes))))
        same = tied.counterexample(Relation("{ W[0] -> W[1] }"))
        self.assertEqual(same.reason, "unordered")
        with self.assertRaises(ValueError):
            order.check_reuse(Reuse(writes, one, reads, in_place=cleanup))
