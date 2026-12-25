import unittest

from icosa import Request
from ordering import orderings, solve


class StatementOrdering(unittest.TestCase):
    def test_ties_and_statement_names(self):
        for case, source, priority in orderings():
            with self.subTest(case=case, priority=priority):
                request = Request(limit=4096, workspace_limit=1 << 20)
                problem, clock = solve(source, priority, request)
                self.assertTrue(clock.is_injective())
                problem.check_order(clock.lex_less_than(clock))
