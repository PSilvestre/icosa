import unittest
from fractions import Fraction

from icosa import BudgetExceeded, Problem, Relation, Request, Schedule, Set


def linear(form, values):
    constant, terms = form
    return constant + sum(values[kind][i] * k for kind, i, k in terms)


def holds(test, value):
    op, divisor, form = test
    n = value(form)
    if op == "divisible":
        return n % divisor == 0
    if op == "excluded":
        return n % divisor != 0
    return {"ge": n >= 0, "eq": n == 0, "ne": n != 0}[op]


def accepts(piece, n, i, j):
    definitions, guards = piece
    values = {"param": [n], "input": [i], "output": [j], "local": []}
    for form, divisor in definitions:
        values["local"].append(linear(form, values) // divisor)
    return all(holds(test, lambda form: linear(form, values)) for test in guards)


def execute(nodes, env):
    """Interpret the snapshot using lexical bindings and integer arithmetic."""
    def value(form):
        constant, terms = form
        return constant + sum(env[index] * k for index, k in terms)

    def passes(guards):
        return all(holds(test, value) for test in guards)

    for node in nodes:
        if node.kind == "call":
            yield node.name, [env[f"x{i}"] for i in range(node.arity)]
        elif node.kind == "if":
            if any(map(passes, node.guards)):
                yield from execute(node.body, env)
        elif node.kind == "let":
            form, divisor = node.value
            yield from execute(node.body, env | {node.index: value(form) // divisor})
        elif node.kind == "scan":
            indices = set()
            for lower, upper, phase, step, guards in node.ranges:
                if passes(guards):
                    lo = max(-(-value(f) // d) for f, d in lower)
                    hi = min(value(f) // d for f, d in upper)
                    indices.update(range(lo + (value(phase) - lo) % step, hi + 1, step))
            for i in sorted(indices):
                yield from execute(node.body, env | {node.index: i})
        else:
            raise AssertionError(node.kind)


class InspectionTests(unittest.TestCase):
    def test_snapshot_retains_declared_spaces_and_empty_groups(self):
        source = "[N]->{ : N>0; []; A[i]:false; P[A[i]->B[]]; Q[A[i]->B[]] }"
        groups = {key: pieces for key, _, pieces in Set(source).basic_pieces()}
        self.assertIn(("parameters",), groups)
        self.assertIn(("tuple", "", 0), groups)
        self.assertEqual(groups["tuple", "A", 1], ())
        for name in ("P", "Q"):
            self.assertIn(("pair", name, ("tuple", "A", 1), ("tuple", "B", 0)), groups)
        ((_, _, ((locals_, _),)),) = Set("{A[i]:exists(q:0<=q<=3 and q!=i)}").basic_pieces()
        self.assertIn(None, locals_)

    def test_sparse_forms_reproduce_relation_membership(self):
        source = (
            "[N]->{ A[i]->B[j]:-7<=i<9 and j=floor((i+N)/3) and j%3!=1 and i!=2;"
            " A[i]->B[2]:-4<=i<=0 and i%2=0 }"
        )
        ((spaces, params, rows),) = Relation(source).basic_pieces()
        self.assertEqual(spaces, (("tuple", "A", 1), ("tuple", "B", 1)))
        self.assertEqual(params, ("N",))
        for n in (-3, 1, 4):
            actual = {(i, j) for i in range(-9, 10) for j in range(-5, 6)
                      if any(accepts(row, n, i, j) for row in rows)}
            expected = {(i, (i + n) // 3) for i in range(-7, 9)
                        if (i + n) // 3 % 3 != 1 and i != 2}
            self.assertEqual(actual, expected | {(-4, 2), (-2, 2), (0, 2)})
        huge = 2**120 + 7
        ((_, _, ((_, guards),)),) = Set(f"{{A[i,j]:j={huge}*i}}").basic_pieces()
        self.assertIn(huge, [abs(k) for _, _, (_, terms) in guards for _, _, k in terms])

    def test_vertex_domains_are_rational_and_owned(self):
        vertices = Set("[N]->{A[x]:2x=N and N>=0; A[x,y]:x=1 and y=2}").vertices()
        by_space = {v.space: v for v in vertices}
        vertex = by_space["tuple", "A", 1]
        self.assertEqual(vertex.evaluate(N=1), (Fraction(1, 2),))
        self.assertIsInstance(vertex.evaluate(N=0)[0], Fraction)
        self.assertIsNone(vertex.evaluate(N=-1))
        self.assertEqual(vertex.domain, Set("[N]->{A[]:N>=0}"))
        self.assertEqual(vertex.denominator, 2)
        self.assertEqual(vertex.numerators, ((0, (("N", 1),)),))
        self.assertEqual(by_space["tuple", "A", 2].evaluate(N=1), (1, 2))
        with self.assertRaises(AttributeError):
            vertex.denominator = 3
        with self.assertRaises(NotImplementedError):
            Set("{A[0]; A[2]}").vertices()

    def test_relative_stride_and_joint_affine_hull(self):
        points = Set("[N]->{A[i,x]:-2<=i<=3 and (x-N-2i)%4=0}")
        self.assertEqual(points.stride(1), ((("tuple", "A", 2), ("periodic", 1, 0)),))
        ((_, (support, numerator, denominator, step)),) = points.fiber_stride(1, [0])
        self.assertEqual(support, Set("[N]->{A[i]:-2<=i<=3}"))
        self.assertEqual(step, 4)
        for n in (-1, 4):
            for i in range(-2, 4):
                offset = linear(numerator, {"param": [n], "input": [i]})
                self.assertEqual((offset - denominator * (n + 2*i)) % (step * denominator), 0)
        for keep in ([0, 0], [1], [2]):
            with self.assertRaises(ValueError):
                points.fiber_stride(1, keep)
        self.assertEqual(Set("{A[-3]}").stride(0)[0][1], ("fixed", -3))
        self.assertIsNone(Set("{A[x]:false}").stride(0)[0][1])
        self.assertEqual(Set("{A[1,3];A[3,7]}").affine_hull(), Set("{A[i,2i+1]}"))
        edge = Relation("[N]->{ A[i]->B[2i+N] : 0<=i<=3 }")
        self.assertEqual(edge.affine_hull(), Relation("[N]->{A[i]->B[2i+N]}"))

    def test_powers_distinguish_path_lengths_from_endpoint_reachability(self):
        edges = Relation("{A[]->B[]; B[]->A[]}")
        paths = edges.powers()
        self.assertTrue(paths.exact)
        self.assertEqual(paths.relation.range().unwrap(), edges.closure().relation)
        upper = edges.powers(budget=0)
        self.assertFalse(upper.exact)
        self.assertTrue(paths.relation <= upper.relation)
        for k in (1, 2, 9, 32):
            self.assertEqual(paths.relation.image(Set(f"{{[{k}]}}")).unwrap(), edges.power(k))
        with self.assertRaises(BudgetExceeded):
            Request(limit=0).run(edges.powers)

    def test_loop_tree_matches_checked_steps_with_overlapping_scans(self):
        clock = Relation(
            "[N]->{A[i,j]->[i,j]:-5<=i<N and -2<=j<=i+3 and j%3=0;"
            " A[i,j]->[i,j]:0<=i<N and -2<=j<=i+2 and j%2=0}"
        )
        schedule = Schedule.from_map(Problem(clock.domain(), []), clock)
        with self.assertRaises(ValueError):
            schedule.loop_tree(split="invalid")
        for split in ("whole", "ordered"):
            tree = schedule.loop_tree(split=split)
            with self.assertRaises(AttributeError):
                tree[0].kind = "call"
            for n in (-6, 0, 5):
                expected = [p for step in schedule.instantiate({"N": n}).steps for p in step]
                self.assertEqual(list(execute(tree, {"$N": n})), expected)
                bound = schedule.loop_tree(known={"N": n}, split=split)
                self.assertEqual(list(execute(bound, {})), expected)
