"""Requests about generated loops."""

import unittest

import icosa
from icosa import Edit, Form, Loops, Problem, Relation, Schedule, Set, Shape


def grid():
    order = Relation("[N] -> { S[i,j] -> [i,j] : 0 <= i,j < N }")
    return Schedule.from_map(Problem(order.domain(), []), order)


def kinds(nodes):
    for node in nodes:
        yield node.kind
        yield from kinds(node.body)


class ShapeTest(unittest.TestCase):
    def test_whole_tiles_have_a_fixed_unrolled_loop(self):
        tiled = grid().edit([Edit.tile([8, 8])])
        full = tiled.whole(2)
        self.assertEqual(full, Set("[N] -> { [a,b] : 0 <= a,b and 8a + 8 <= N and 8b + 8 <= N }"))
        inner = Loops.at(3).within(full)
        shape = Shape().cut(full).form(inner, Form.unroll(4)).need(inner, "fixed")
        nodes = tiled.loop_tree(shape=shape)
        counts = []

        def visit(nodes):
            for node in nodes:
                counts.append(node.count)
                visit(node.body)

        visit(nodes)
        self.assertIn(2, counts)
        self.assertEqual(icosa.rust(nodes), tiled.rust(shape=shape))
        with self.assertRaisesRegex(ValueError, "no fixed count"):
            tiled.loops(shape=Shape().need(Loops.at(3), "fixed"))

    def test_requests_leave_the_old_shape_as_it_was(self):
        base = Shape()
        self.assertEqual(repr(Form.unroll(4)), "Form.unroll(4)")
        base.form(Loops.at(0), Form.separate()).cut(Set("{ [i] : i < 4 }"))
        self.assertEqual(grid().loops(shape=base), grid().loops())
        with self.assertRaisesRegex(ValueError, "fixed"):
            base.need(Loops.all(), "small")

    def test_copies_give_constant_index_values(self):
        slot = Relation("{ S[i,j] -> [i mod 2] }")
        shape = Shape().form(Loops.at(0), Form.unroll(2, aligned=True)).index("slot", slot)
        block = next(node for node in grid().loop_tree(shape=shape) if node.kind == "let")
        text = str(block)
        self.assertIn("slot=[0]", text)
        self.assertIn("slot=[1]", text)

    def test_outline_gives_a_host_and_its_kernels(self):
        shape = Shape().form(Loops.at(1), Form.mark("row"))
        nodes = grid().loop_tree(shape=shape)
        self.assertIn("mark", list(kinds(nodes)))
        host, kernels = icosa.outline(nodes, "row")
        (kernel,) = kernels
        launch = host[0].body[0]
        self.assertEqual((launch.kind, launch.kernel, launch.arguments), ("launch", 0, ("x0",)))
        self.assertEqual([index for index, _ in kernel.parameters], ["x0"])
        self.assertIn("launch", icosa.rust(host))
        self.assertIn("pub fn run", icosa.rust(kernel.body))

    def test_facts_stay_as_an_assumption(self):
        even = grid().loop_tree(context=Set("[N] -> { : N mod 2 = 0 and N > 0 }"))
        self.assertEqual(even[0].kind, "assume")
        self.assertEqual(len(even[0].guards), 1)
        self.assertNotIn("assume", kinds(grid().loop_tree(context={"N": 4})))

    def test_a_mark_moves_with_its_level(self):
        marked = grid().edit([Edit.mark("row", level=1), Edit.tile([4])])
        self.assertIn("mark row:\n            for x1", marked.loops())
        inside = Shape().form(Loops.marked("row"), Form.unroll(2))
        self.assertIn("for t", marked.loops(shape=inside))


if __name__ == "__main__":
    unittest.main()
