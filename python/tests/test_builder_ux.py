import unittest

import icosa as ic


class SymbolicExpressions(unittest.TestCase):
    def test_ranges_bind_coordinates_and_leave_parameters_free(self):
        N, M = ic.params("N M")
        i, j = ic.indices("i j")
        A, B = ic.spaces("A B")
        grid = A[i, j].where(i.in_range(N), j.in_range(-1, M))
        self.assertEqual(grid, ic.Set("[N,M] -> { A[i,j] : 0 <= i < N and -1 <= j < M }"))
        self.assertEqual(
            A[i].to(B[i + 1], i.in_range(M, N)),
            ic.Relation("[N,M] -> { A[i] -> B[i+1] : M <= i < N }"),
        )
        self.assertTrue(A[i].where(i.in_range(0)).is_empty())
        self.assertTrue(A[i].where(i.in_range(3, -1)).is_empty())

    def test_separate_names_and_nested_expressions(self):
        N, M = ic.params("N", "M")
        i, j = ic.indices("i", "j")
        A, B = ic.spaces("A", "B")
        self.assertEqual(repr(A), "A")
        self.assertEqual(repr(i + 1), "i + 1")
        self.assertEqual(repr(N - (i + 1)), "N - (i + 1)")
        self.assertEqual(repr(2 * (j + 1)), "2 * (j + 1)")
        self.assertEqual(repr((i + 1) // 2), "(i + 1) // 2")
        self.assertEqual(repr(-(i % 3)), "-(i % 3)")
        self.assertEqual(repr(i.max(0).min(N)), "min(max(i, 0), N)")
        self.assertEqual(repr(A[i, j] | B[i + 1, j - 1]), "A[i, j] | B[i + 1, j - 1]")
        self.assertEqual(repr((i < N) & (j != M)), "(i < N) & (j != M)")
        self.assertEqual(repr(~(i == j)), "~(i == j)")

    def test_chained_comparisons_suggest_two_alternatives(self):
        i = ic.var("i")
        N = ic.param("N")
        A = ic.Space("A")
        with self.assertRaisesRegex(TypeError, r"where\(0 <= i, i < N\).*in_range\(N\)"):
            A[i].where(0 <= i < N)

    def test_membership_requires_one_concrete_point_in_a_fixed_set(self):
        A, B = ic.spaces("A B")
        i = ic.var("i")
        N = ic.param("N")
        domain = A[i].where(i.in_range(N))
        with self.assertRaisesRegex(ValueError, "bind"):
            _ = A[0] in domain
        points = domain.bind({"N": 2**100})
        self.assertIn(A[2**100 - 1], points)
        self.assertNotIn(A[2**100], points)
        self.assertNotIn(B[0], points)
        self.assertIn(B[()], B[()].where())
        for symbolic in (A[i], A[N], A[0] | A[1]):
            with self.assertRaisesRegex(TypeError, "concrete point"):
                _ = symbolic in points
