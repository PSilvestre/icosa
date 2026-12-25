import copy
import pickle
import unittest

import icosa as ic


def problem():
    domain = ic.Set("[N] -> { A[i] : 0 <= i < N; B[i] : 0 <= i < N }")
    read = ic.Relation("{ A[i] -> B[i] }")
    return ic.Problem(domain, [ic.Rule.before("read", read), ic.Rule.near("reuse", read)])


class Values(unittest.TestCase):
    def test_copies_and_pickles_keep_the_value(self):
        p = problem()
        for value in (p.domain, p.rules[0].pairs, p.rules[1], ic.Space("A")):
            with self.subTest(value=value):
                self.assertEqual(pickle.loads(pickle.dumps(value)), value)
                self.assertIs(copy.copy(value), value)
                self.assertIs(copy.deepcopy([value])[0], value)

    def test_a_problem_a_schedule_and_a_case_can_be_pickled(self):
        p = problem()
        restored = pickle.loads(pickle.dumps(p))
        self.assertEqual((restored.domain, restored.rules), (p.domain, p.rules))
        schedule = p.solve()
        stored = pickle.loads(pickle.dumps(schedule))
        self.assertEqual(stored.map(), schedule.map())
        self.assertEqual(stored.bands(), schedule.bands())
        case = ic.Case(p, "auto", limit=10**9)
        self.assertEqual(pickle.loads(pickle.dumps(case)).to_json(), case.to_json())

    def test_a_problem_gives_back_its_parts(self):
        p = problem()
        kinds = {rule.name: rule.kind for rule in p.rules}
        self.assertEqual(kinds, {"read": "before", "reuse": "near"})
        self.assertEqual(p.rules[0].pairs, ic.Relation("[N] -> { A[i] -> B[i] : 0 <= i < N }"))
        schedule = p.solve()
        self.assertEqual(schedule.problem.domain, p.domain)
        self.assertEqual(schedule.problem.rules, p.rules)

    def test_parameters_can_be_keywords(self):
        p = problem()
        schedule = p.solve()
        self.assertEqual(schedule.instantiate(N=3).steps, schedule.instantiate({"N": 3}).steps)
        self.assertEqual(p.wavefronts(N=2).steps, p.wavefronts({"N": 2}).steps)
        for query in (p.linearize, schedule.instantiate):
            with self.assertRaises(TypeError):
                query(N=3, M=1)

    def test_a_supplied_plan_is_checked(self):
        p = problem()
        plan = p.check_plan([[("A", [0])], [("B", [0])]], N=1)
        self.assertEqual(plan.steps, [[("A", [0])], [("B", [0])]])
        with self.assertRaises(ic.Violation) as failure:
            p.check_plan([[("B", [0])], [("A", [0])]], N=1)
        self.assertEqual(failure.exception.rule, "read")
        with self.assertRaises(ValueError):
            p.check_plan([[("A", [0])]], N=1)

    def test_an_event_is_a_member(self):
        points = ic.Set("{ A[i] : 0 <= i < 4 }")
        self.assertIn(("A", [3]), points)
        self.assertNotIn(("A", [4]), points)

    def test_a_pullback_gives_the_times_of_the_images(self):
        coarse = ic.Problem(ic.Set("{ T[i] : 0 <= i < 2 }"), ic.Relation("{ T[i] -> T[i+1] }"))
        instances = ic.Set("{ A[i] : 0 <= i < 2; B[i] : 0 <= i < 2 }")
        fine = ic.Problem(instances, ic.Relation("{ A[i] -> B[i] }"))
        parent = ic.Relation("{ A[i] -> T[i] : 0 <= i < 2; B[i] -> T[i] : 0 <= i < 2 }")
        schedule = coarse.solve().pullback(fine, parent, ["A", "B"])
        fine.check(schedule)
        order = sorted(schedule.map().pairs(), key=lambda pair: pair[1][1])
        self.assertEqual([name for (name, _), _ in order], ["A", "B", "A", "B"])

    def test_results_without_an_answer_share_one_base(self):
        for name in ("Cancelled", "Deadline", "Limit", "Stalled", "Violation"):
            self.assertTrue(issubclass(getattr(ic, name), ic.Error))
        self.assertTrue(issubclass(ic.Error, RuntimeError))
        with self.assertRaises(ic.Error):
            ic.Request(limit=0).run(problem)


if __name__ == "__main__":
    unittest.main()
