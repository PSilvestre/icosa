import unittest
from concurrent.futures import ThreadPoolExecutor

from icosa import (
    Builder,
    Cancelled,
    Context,
    Cycle,
    Deadline,
    Exhausted,
    Expr,
    Form,
    Goals,
    Limit,
    Loops,
    MemoryBudget,
    Piecewise,
    Problem,
    RationalSet,
    Relation,
    Request,
    Rule,
    Schedule,
    Set,
    Shape,
    Solver,
    Space,
    Stalled,
    Unbounded,
    Violation,
    param,
    spaces,
    var,
)

SOLVERS = {"shared": Solver.shared, "pluto": Solver.pluto, "feautrier": Solver.feautrier}


class Api(unittest.TestCase):
    def test_piecewise_evaluation(self):
        f = Piecewise(Relation("[N] -> { A[i] -> B[floor(i/3)+N] }"))
        g = Piecewise(Relation("{ A[i] -> B[-i] }"))
        output = Piecewise(Relation("{ B[j] -> C[j+1] }"))
        with self.assertRaises(ValueError):
            Piecewise(Relation("{ A[i] -> B[j] : i <= j <= i+1 }"))
        total = (f + g).min(f - g).restrict(Set("{ A[i] : i < 10 }")).then(output)
        doubled = 2 * total
        self.assertEqual(doubled.graph, (total * 2).graph)
        fast = doubled.prepare()
        for i in range(-10, 12):
            p = ("A", [i])
            value = i // 3 + (1 << 80)
            expected = ("C", [2 * (value - abs(i) + 1)]) if i < 10 else None
            self.assertEqual(doubled.evaluate(p, N=1 << 80), expected)
            self.assertEqual(fast.evaluate(p, {"N": 1 << 80}), expected)
        self.assertEqual(f.max(g).evaluate(("A", [-2]), N=0), ("B", [2]))
        with self.assertRaises(TypeError):
            fast.evaluate(("A", [0]), other=1)

    def test_partial_parameter_binding(self):
        size = 1 << 100
        domain = Set("[N,offset]->{A[i]:offset<=i<offset+N}")
        shift = Relation("[offset]->{A[i]->B[i-offset]}")
        params = {"offset": -size, "unused": 7}
        bound = domain.bind(params)
        self.assertEqual(bound.parameters, ["N"])
        self.assertEqual(bound.count({"N": 4}), 4)
        self.assertEqual(shift.bind(params).image(bound), Set("[N]->{B[i]:0<=i<N}"))
        self.assertEqual(domain.parameters, ["N", "offset"])

    def test_symbolic_totals_per_input(self):
        edges = Relation("[N]->{A[i]->B[j]:0<=j<i and j<N; A[i]->B[0]:i>0 and N>0}")
        outputs = edges.fibers(["k"])
        costs = Relation("{B[j]->[2*j+1]}")
        count = outputs.cardinality()
        total = outputs.weighted(costs)
        moment = outputs.moment([0])
        self.assertEqual(count.above(3), Set("[N,k]->{[]:k>3 and N>3}"))
        for k in (-2, 0, 3, 5, 9):
            params = {"k": k, "N": 5}
            size = max(0, min(k, 5))
            self.assertEqual(count(params), size)
            self.assertEqual(total(params), size**2)
            self.assertEqual(outputs.sum(0, params), moment(params))
        with self.assertRaises(ValueError):
            edges.fibers(["N"])
        with self.assertRaises(Limit):
            outputs.weighted(costs, budget=0)
        unbounded = Relation("{A[i]->B[j]:0<=i<=3 and j>=i}")
        self.assertEqual(unbounded.infinite_fibers(), Set("{A[i]:0<=i<=3}"))


    def test_inspect_execution_after_dropping_problem(self):
        domain = Set("[N]->{A[i]:0<=i<N;B[i]:0<=i<N}")
        data = Relation("{A[i]->B[i]}")
        scoped = data.restrict(domain, domain)
        rules = [Rule.before("data", data), Rule.near("reuse", data)]
        order = Goals().tie_break(["B", "A"])
        aligned = Goals().align(data).tie_break(["B", "A"])
        with self.assertRaisesRegex(ValueError, "needs a tier"):
            Problem(domain, rules).solve(Solver.feautrier(goals=aligned))
        for solver in SOLVERS.values():
            goals = order if solver is Solver.feautrier else aligned
            result = Problem(domain, rules).solve(solver(goals=goals))
            self.assertTrue(result.guarantees(scoped))
            self.assertFalse(result.guarantees(scoped.reverse()))
            with self.assertRaisesRegex(ValueError, "outside domain"):
                result.guarantees(data)
            with self.assertRaises(Limit) as failure:
                result.instantiate({"N": 3}, limit=5)
            self.assertTrue(failure.exception.resource)
            with self.assertRaises(Limit):
                Request(limit=0).run(lambda: result.instantiate({"N": 3}))
            req = Request(context=Context(1))
            plan = req.run(lambda: result.instantiate({"N": 3}))
            self.assertEqual(req.stats["pivots"], 0)
            self.assertTrue(plan.guarantees(scoped))
            self.assertFalse(plan.guarantees(scoped.reverse()))
            steps = plan.steps
            trace = [p for step in steps for p in step]
            ordered = sorted(result.map().pairs({"N": 3}), key=lambda pair: pair[1][1])
            self.assertEqual(trace, [p for p, _ in ordered])
            self.assertEqual(list(plan.observations), ["reuse"])
            obs = plan.observations["reuse"]

            def tick(event):
                return next(i for i, step in enumerate(steps) if event in step)

            pairs = scoped.pairs({"N": 3})
            self.assertIn(obs.pair, pairs)
            a, b = obs.pair
            self.assertEqual(obs.gap, tick(b) - tick(a))
            self.assertEqual(obs.gap, max(tick(y) - tick(x) for x, y in pairs))
            empty = result.instantiate({"N": 0})
            self.assertEqual(empty.steps, [])
            self.assertEqual(empty.observations, {})

    def test_cycle_witnesses_and_inconclusive_checks(self):
        p = Problem.parse("""
            domain=[N]->{A[];B[];C[]}
            first={A[]->B[]}
            back=[N]->{B[]->A[]:N=1}
            irrelevant={A[]->C[]}
        """)
        with self.assertRaises(Stalled):
            p.solve()
        self.assertIsNone(p.diagnose_cycle({"N": 0}))
        with self.assertRaises(Limit):
            p.diagnose_cycle({"N": 1}, limit=2)
        with self.assertRaises(Limit):
            Request(limit=0).run(lambda: p.diagnose_cycle({"N": 1}))
        cycle = p.diagnose_cycle({"N": 1})
        assert cycle is not None
        self.assertEqual(cycle.kind, "cycle")
        self.assertEqual(cycle.rules, ["first", "back"])
        edges = cycle.witnesses
        self.assertEqual(len(edges), 2)
        for i, edge in enumerate(edges):
            self.assertEqual(edge.before, edges[i - 1].after)
            self.assertEqual(edge.parameters, {"N": 1})
        self.assertEqual(cycle.clocks, [])
        with self.assertRaises(Cycle) as failure:
            p.linearize({"N": 1})
        self.assertEqual(failure.exception.edges, [(e.before, e.rule, e.after) for e in edges])

    def test_family_conflict_is_independent_of_finite_cycles(self):
        p = Problem.parse("domain={A[i]:0<=i<3}\nprev={A[i]->A[i-1]}")
        self.assertIsNone(p.diagnose_cycle())
        with self.assertRaises(Limit):
            Request(limit=0).run(p.diagnose_family)
        with self.assertRaises(Limit):
            p.diagnose_family(Solver.shared(budget=0))
        with self.assertRaises(ValueError):
            p.diagnose_family("pluto")
        conflict = p.diagnose_family()
        assert conflict is not None
        self.assertEqual(conflict.kind, "exhausted")
        self.assertEqual(conflict.rules, ["prev"])
        edge, = conflict.witnesses
        self.assertEqual(edge.rule, "prev")
        self.assertEqual(edge.before[1][0], edge.after[1][0] + 1)
        (coefficients, offsets), = conflict.clocks
        self.assertEqual(coefficients, [1])
        self.assertEqual([name for name, _ in offsets], ["A"])
        self.assertIsNone(p.diagnose_family(Solver.shared(coefficients=[[-1]])))

    def test_order_failures_preserve_direction_and_missing_pairs(self):
        edge = Relation("[N]->{A[N]->B[]:N=5}")
        domain = Set("[N]->{A[N];B[]}")
        p = Problem(domain, [Rule.before("publish", edge)])
        p.check_order(edge)
        for order, reason in [(edge - edge, "unordered"), (edge.reverse(), "reversed")]:
            with self.assertRaises(Violation) as failure:
                p.check_order(order)
            err = failure.exception
            self.assertEqual(err.rule, "publish")
            self.assertEqual(err.reason, reason)
            self.assertEqual((err.before, err.after, err.parameters), edge.sample())

    def test_symbolic_order_and_endpoint_queries(self):
        domain = Set("{A[i]:0<=i<4}")
        edges = Relation("{A[i]->A[i-1]}")
        times = Problem(domain, edges).solve().map()
        order = times.lex_less_than(times)
        self.assertEqual(order, domain.lex_less_than(domain).reverse())
        self.assertTrue(edges.restrict(domain, domain) <= order)
        self.assertEqual((edges.restrict(source=domain) - order).sample(),
                         (("A", [0]), ("A", [-1]), {}))
        self.assertEqual(edges.restrict(target=domain).domain(), Set("{A[i]:1<=i<=4}"))
        self.assertIsNone((order - order).sample())
        self.assertIsNone((domain - domain).sample())
        self.assertEqual(Set(f"[N]->{{A[N]:N={2**100}}}").sample(),
                         (("A", [2**100]), {"N": 2**100}))

    def test_solve_objectives_are_local(self):
        domain = Set("{ A[i]:0<=i<4; B[0] }")
        deps = Relation("{ A[i]->A[i+1] }")
        early = Relation("{ A[0]->B[0] }")
        late = Relation("{ A[3]->B[0] }")
        p = Problem(domain, deps)
        baseline = p.solve().map()
        first = p.solve(Solver.pluto(goals=Goals().near(early)))
        second = p.solve(Solver.pluto(goals=Goals().near(late)))
        self.assertNotEqual(first.map(), second.map())
        self.assertEqual(p.solve().map(), baseline)
        named = Problem(domain, [
            Rule.before("dependencies", deps),
            Rule.near("near", late),
            Rule.align("align", early),
        ])
        goals = Goals().tier({"near": 1, "align": 2}).tie_break(["B", "A"])
        for solver in SOLVERS.values():
            result = p.solve(solver(goals=goals.near(late).align(early)))
            expected = named.solve(solver(goals=goals))
            self.assertEqual(result.map(), expected.map())
            self.assertEqual(result.bands(), expected.bands())
            self.assertEqual(result.rust(), expected.rust())
            self.assertEqual(result.instantiate().observations, {})
            self.assertEqual(set(expected.instantiate().observations), {"near", "align"})
        with self.assertRaisesRegex(ValueError, "duplicate rule"):
            named.solve(Solver.pluto(goals=Goals().near(early)))
        with self.assertRaisesRegex(ValueError, "unknown endpoint"):
            p.solve(Solver.pluto(goals=Goals().align(Relation("{ A[0]->X[] }"))))
        with self.assertRaisesRegex(ValueError, "duplicate statement"):
            p.solve(Solver.pluto(goals=Goals().tie_break(["B", "B"])))

    def test_solver_options_and_tie_order(self):
        p = Problem.parse("domain={ A[]; B[] }")
        first = p.solve(Solver.pluto(goals=Goals().tie_break(["A", "B"])))
        other = p.solve(Solver.pluto(goals=Goals().tie_break(["B", "A"])))
        self.assertNotEqual(first.map(), other.map())
        reverse = Problem.parse("domain={ A[i]:0<=i<4 }\nedge={ A[i]->A[i-1] }")
        with self.assertRaises(Exhausted):
            reverse.solve("shared")
        solver = Solver.shared(coefficients=[[-1]], max_offset=0)
        times = reverse.solve(solver).map()
        self.assertEqual(times.domain(), Set("{ A[i]:0<=i<4 }"))
        with self.assertRaises(ValueError):
            reverse.solve("invalid")
        with self.assertRaises(TypeError):
            reverse.solve(1)

    def test_solver_names_and_explicit_defaults_agree(self):
        p = Problem.parse("domain={ A[i]:0<=i<4; B[0] }\nedge={ A[i]->A[i+1] }")
        for name, solver in SOLVERS.items():
            default, explicit = Request(), Request()
            a = default.run(lambda: p.solve(name))
            b = explicit.run(lambda: p.solve(solver(budget=100_000)))
            self.assertEqual(a.bands(), b.bands())
            self.assertEqual(a.map(), b.map())
            self.assertEqual(default.stats, explicit.stats)
        with self.assertRaises(Limit):
            p.solve(Solver.shared(budget=0))

    def test_solve_preserves_one_checked_result(self):
        p = Problem.parse("""
            domain=[N]->{A[i]:0<=i<N;B[i]:0<=i<N}
            data=[N]->{A[i]->B[i]}
            reuse=[N]->{A[i]~B[i]}
        """)
        ctx = Context(2)
        goals = Goals().tier({"reuse": 2}).tie_break(["B", "A"])
        for solver in (Solver.pluto, Solver.feautrier):
            separate = solver(goals=goals, fusion="separate")
            request = Request(context=ctx)
            result = request.run(lambda: p.solve(separate))
            self.assertIsInstance(result, Schedule)
            stats = request.stats
            self.assertGreater(stats["total"], 0)
            self.assertEqual(result.map(), p.solve(separate).map())
            bands = result.bands()
            self.assertTrue(bands)
            for band in bands:
                self.assertEqual(band.coincident, [result.is_parallel(k) for k in band.levels])
            bands.clear()
            self.assertTrue(result.bands())
            for n in (3, 5):
                lowered = Request(context=ctx).run(lambda: result.rust(context={"N": n}))
                self.assertIn("pub fn run", lowered)
                plan = result.instantiate({"N": n})
                self.assertEqual(sum(map(len, plan.steps)), 2 * n)
            self.assertEqual(request.stats, stats)

    def test_result_outlives_problem_and_failed_lowering(self):
        p = Problem.parse("domain={A[i]:0<=i<4; B[0]}\nreuse={A[3]~B[0]}")
        solver = Solver.shared(weights=[("reuse", 0, 3)])
        result = p.solve(solver)
        times = p.solve(solver).map()
        source = result.rust()
        del p
        self.assertEqual([band.levels for band in result.bands()], [range(1)])
        self.assertEqual(result.map(), times)
        with self.assertRaises(TypeError):
            result.rust(shape="invalid")
        with self.assertRaises(Limit):
            Request(limit=0).run(result.rust)
        self.assertEqual(result.rust(), source)

    def test_solves_are_independent(self):
        p = Problem.parse("""
            domain={A[i]:0<=i<4; B[0]}
            chain={A[i]->A[i+1]}
            early={A[0]~B[0]}
            late={A[3]~B[0]}
        """)
        early = Solver.pluto(goals=Goals().tier({"early": 1}))
        search = Request()
        first = search.run(lambda: p.solve(early))
        second = p.solve(Solver.pluto(goals=Goals().tier({"late": 1})))
        with self.assertRaises(Limit):
            Request(limit=0).run(p.solve)
        with self.assertRaises(Stalled):
            p.solve(Solver.pluto(max_coefficient=0))
        self.assertNotEqual(first.map(), second.map())
        lowering = Request()
        self.assertNotEqual(lowering.run(first.rust), second.rust())
        self.assertGreater(search.stats["distances"], 0)
        self.assertEqual(lowering.stats["distances"], 0)

    def test_schedule_with_dependencies_only(self):
        domain = Set("{ A[i] : 0 <= i < 4; B[] }")
        previous = Relation("{ A[i] -> A[i-1] }")
        times = Problem(domain, previous).solve().map()
        self.assertEqual(times.domain(), domain)
        self.assertTrue(times.is_injective())
        ordered = sorted(times.pairs(), key=lambda pair: pair[1][1])
        self.assertEqual([x[0] for (name, x), _ in ordered if name == "A"], [3, 2, 1, 0])
        with self.assertRaisesRegex(ValueError, "unknown endpoint"):
            Problem(domain, Relation("{ A[i] -> X[i] }"))
        with self.assertRaises(Stalled):
            Problem(domain, Relation("{ A[0] -> A[0] }")).solve()

    def test_a_solve_skips_parallelism_queries(self):
        p = Problem.parse("domain={A[i]:0<=i<4}\nnext={A[i]->A[i+1]}")
        request = Request()
        times = request.run(p.solve).map()
        limit = request.stats["total"]
        self.assertEqual(Request(limit=limit).run(p.solve).map(), times)
        with self.assertRaises(Limit):
            Request(limit=limit).run(lambda: p.solve().bands())

    def test_linearize_needs_no_clock(self):
        p = Problem.parse("domain={A[i]:0<=i<3}\nprev={A[i]->A[i-1]}")
        with self.assertRaises(Exhausted):
            p.solve("shared")
        with self.assertRaises(Limit):
            p.linearize(limit=2)
        with self.assertRaises(Limit):
            Request(limit=0).run(p.linearize)
        plan = Request(context=Context(2)).run(lambda: p.linearize(limit=3))
        del p
        self.assertEqual(plan.steps, [[("A", [i])] for i in (2, 1, 0)])

    def test_memory_uses_the_selected_tie_order_within_one_step(self):
        p = Problem.parse("domain={P[]; Q[]; R[]; S[]}\nread={P[]->R[]; Q[]->S[]}")
        buffers = {"P": (64, ["read"]), "Q": (64, ["read"])}
        first, second = [
            p.solve(Solver.pluto(goals=Goals().tie_break(list(names)))).instantiate()
            for names in ("PRQS", "PQRS")
        ]
        del p
        for plan, expected in [(first, 64), (second, 128)]:
            req = Request(context=Context(1))
            out = req.run(lambda: plan.memory(buffers))
            self.assertEqual(out.peak_bytes, expected)
            self.assertEqual(out.reserved_bytes, expected)
            self.assertEqual([[p for p, _ in step] for step in out.steps], plan.steps)
            self.assertEqual(req.stats["caller"], 4)
            self.assertEqual(req.stats["pivots"], 0)
            self.assertEqual(req.stats["samples"], 0)
        with self.assertRaises(MemoryBudget) as failure:
            second.memory(buffers, budget_bytes=64)
        self.assertEqual(failure.exception.reserved, 128)
        self.assertEqual(first.memory(buffers, budget_bytes=64).capacities, [64])

    def test_memory_reuses_parameters_after_changing_goals(self):
        p = Problem.parse("""
            domain=[N]->{P[i]:0<=i<N; R[i]:0<=i<N}
            produce={P[i]->P[i+1]}
            consume={R[i]->R[i+1]}
            read={P[i]->R[i]}
        """)
        buffers = {"P": (16 * Expr("N"), ["read"])}
        early, late = [
            p.solve(Solver.shared(goals=Goals().near(Relation(near)).tie_break(["P"])))
            for near in ("{P[0]->R[0]}", "{P[3]->R[0]}")
        ]
        plan = late.instantiate({"N": 4})
        with self.assertRaises(Limit):
            Request(limit=0).run(lambda: plan.memory(buffers))
        cancelled = Request()
        cancelled.cancel()
        with self.assertRaises(Cancelled):
            cancelled.run(lambda: plan.memory(buffers))
        self.assertEqual(plan.memory(buffers).peak_bytes, 256)
        self.assertEqual(plan.memory({"P": (64, [])}).peak_bytes, 64)
        self.assertEqual(early.instantiate({"N": 4}).memory(buffers).peak_bytes, 64)
        self.assertEqual(early.instantiate({"N": 2}).memory(buffers).peak_bytes, 32)
        self.assertEqual(plan.memory(buffers).capacities, [64] * 4)

    def test_memory_validates_empty_bindings_and_declared_read_sources(self):
        p = Problem.parse("""
            domain=[N]->{A[i]:0<=i<N; B[i]:0<=i<N}
            read={A[i]->B[i]}
            reuse={A[i]~B[i]}
        """)
        plan = p.solve().instantiate({"N": 0})
        self.assertEqual(plan.memory({"A": (64, ["read"])}).steps, [])
        for buffers in (
            {"X": (4, [])}, {"B": (4, ["read"])}, {"A": (4, ["reuse"])},
            {"A": (0, [])}, {"A": (Expr("M"), [])},
        ):
            with self.assertRaises(ValueError):
                plan.memory(buffers)

    def test_memory_plan(self):
        p = Problem.parse("""
            domain = [N] -> { A[i]:0<=i<N; B[i]:0<=i<N }
            read = [N] -> { A[i]->B[i] }
        """)
        buffers = {"A": (64, ["read"])}
        params = {"N": 4}
        request = Request(context=Context(2))
        out = request.run(lambda: p.memory_plan(buffers, params))
        self.assertEqual((out.peak_bytes, out.reserved_bytes, out.capacities), (64, 64, [64]))
        self.assertEqual(out.steps, [
            [((name, [i]), slot)] for i in range(4) for name, slot in (("A", 0), ("B", None))
        ])
        self.assertGreater(request.stats["caller"], 0)
        self.assertEqual(p.linearize(params).memory(buffers).peak_bytes, 256)
        for solver in ("shared", "pluto", "feautrier"):
            plan = p.solve(solver).instantiate(params)
            profile = plan.memory(buffers)
            self.assertEqual([[p for p, _ in step] for step in profile.steps], plan.steps)
            self.assertGreaterEqual(profile.peak_bytes, out.peak_bytes)
        with self.assertRaises(ValueError):
            p.memory_plan({"A": (64, ["missing"])}, params)
        with self.assertRaises(Limit):
            Request(limit=0).run(lambda: p.memory_plan(buffers, params))

    def test_memory_budget_and_symbolic_sizes(self):
        p = Problem.parse("domain=[N]->{A[i]:0<=i<N;B[i]:0<=i<N}\nread=[N]->{A[i]->B[i]}")
        buffers = {"A": (((Expr("N") + 1) // 2) * 32, ["read"])}
        for n, size in [(3, 64), (5, 96)]:
            plan = p.memory_plan(buffers, {"N": n}, budget_bytes=size)
            self.assertEqual(plan.reserved_bytes, size)
        with self.assertRaises(MemoryBudget) as failure:
            p.memory_plan(buffers, {"N": 3}, budget_bytes=63)
        self.assertEqual(failure.exception.budget, 63)
        self.assertEqual(failure.exception.reserved, 64)
        with self.assertRaises(MemoryBudget) as failure:
            p.linearize({"N": 3}).memory(buffers, budget_bytes=63)
        self.assertEqual(failure.exception.budget, 63)
        self.assertEqual(failure.exception.reserved, 192)
        with self.assertRaises(ValueError):
            p.memory_plan({"A": (Expr("M"), [])}, {"N": 3})

    def test_rational_tuples(self):
        half = RationalSet("{rat: X[i]: 2i=1}").simplify()
        self.assertEqual(half.pieces[0][0], "X")
        self.assertTrue(half.integer_points().is_empty())
        interval = RationalSet("[N]->{rat: T[1/2:N/2]}")
        self.assertEqual(interval.parameters, ["N"])
        self.assertEqual(RationalSet(str(interval)).integer_points(), Set("[N]->{T[i]: 1<=i and 2i<=N}"))

    def test_indexed_spaces_make_sets_and_relations(self):
        N = param("N")
        i = var("i")
        A, C = spaces("A", "C")
        with self.assertRaises(TypeError):
            iter(A)
        points = A[i] | C[i]
        domain = points.where(0 <= i, i < N)
        deps = A[i].to(C[i])
        self.assertEqual(domain, Set("[N]->{A[i]:0<=i<N; C[i]:0<=i<N}"))
        self.assertEqual(deps, Relation("{A[i]->C[i]}"))
        self.assertEqual(points.where(), Set("{A[i];C[i]}"))
        self.assertEqual(points.where(i == 1), Set("{A[1];C[1]}"))
        plan = Problem(domain, deps).solve().instantiate({"N": 3})
        self.assertTrue(plan.guarantees(deps.restrict(domain, domain)))
        self.assertEqual(A[i].to(C[N - 1 - i], 0 <= i, i < N),
                         Relation("[N]->{A[i]->C[N-1-i]:0<=i<N}"))
        self.assertEqual(Space("Done")[()].to(C[N], N > 0),
                         Relation("[N]->{Done[]->C[N]:N>0}"))

    def test_stencil_and_symbolic_images(self):
        A, B = spaces("A", "B")
        i, j = var("i"), var("j")
        deps = A[i, j].to(A[i + 1, j]) | A[i, j].to(A[i, j + 1])
        self.assertEqual(deps, Relation("{A[i,j]->A[i+1,j];A[i,j]->A[i,j+1]}"))
        self.assertEqual(deps.image(A[0, 0].where()), Set("{A[0,1]; A[1,0]}"))
        self.assertEqual(deps.preimage(A[1, 1].where()), Set("{A[0,1]; A[1,0]}"))
        reads = A[i].to(B[i % 3], 0 <= i, i < param("N"))
        selected = B[1].where()
        self.assertEqual(reads.preimage(selected), Set("[N]->{A[i]:0<=i<N and i%3=1}"))
        self.assertEqual(reads.preimage(selected), reads.reverse().image(selected))
        self.assertEqual(reads.image(Set("[M]->{A[i]:0<=i<M}")).parameters, ["M", "N"])
        self.assertTrue(reads.image(selected).is_empty())
        self.assertEqual(A[2**190].where().points(), [("A", [2**190])])

    def test_symbol_scope_is_local_to_each_piece(self):
        A, B = spaces("A", "B")
        i = var("i")
        n = param("N")
        local = var("N")
        self.assertEqual((A[local] | B[n]).where(), Set("[N]->{A[i]; B[N]}"))
        with self.assertRaisesRegex(ValueError, "unbound symbol"):
            (A[i] | B[0]).where(i < n)
        with self.assertRaisesRegex(ValueError, "unbound symbol"):
            A[i].to(B[i], i < var("typo"))
        with self.assertRaisesRegex(ValueError, "both a parameter and a local"):
            A[local].where(local < n)
        with self.assertRaisesRegex(ValueError, "both a parameter and a local"):
            A[n].to(B[local])
        with self.assertRaisesRegex(ValueError, "one tuple"):
            (A[i] | B[i]).to(B[i])
        with self.assertRaises(TypeError):
            A[i].where(0 <= i < n)
        with self.assertRaises(TypeError):
            A[i].where(True)
        with self.assertRaises(ValueError):
            A[i // 0].where()
        self.assertEqual(A[i].where(i < n).parameters, ["N"])
        with self.assertRaises(ValueError):
            Builder(["N", "N"])
        with self.assertRaises(ValueError):
            Builder(["N"]).exists(["N"])
        k = var("k")
        evens = Builder().exists(["k"]).set(("A", [i]), [i == 2 * k, i < n])
        self.assertEqual(evens, Set("[N]->{A[i]:i%2=0 and i<N}"))

    def test_build_and_schedule(self):
        b = Builder(["N"])
        i, n = Expr("i"), Expr("N")
        a, c = ("A", [i]), ("C", [i])
        domain = b.set(a, [0 <= i, i < n]) | b.set(c, [0 <= i, i < n])
        edge = b.relation(a, c)
        problem = Problem(domain, [Rule.before("data", edge), Rule.near("reuse", edge)])
        parsed = Problem.parse("""
            params = [N]
            domain = A[i] : 0 <= i < N; C[i] : 0 <= i < N
            data = A[i] -> C[i]
            reuse = A[i] ~ C[i]
        """)
        for solver in SOLVERS:
            times = problem.solve(solver).map()
            self.assertTrue(times.is_injective())
            self.assertEqual(times.domain(), domain)
            self.assertEqual(times, parsed.solve(solver).map())
        with self.assertRaises(ValueError):
            problem.solve(Solver.shared(weights=[("missing", 0, 9)]))
        with self.assertRaises(TypeError):
            b.set(a, [0 <= i < n])

    def test_goals_and_affine_options(self):
        p = Problem.parse("""
            domain = { A[i]:0<=i<=3; B[0] }
            chain = { A[i]->A[i+1] }
            early = { A[0]~B[0] }
            late = { A[3]~B[0] }
        """)
        early = Goals().tier({"early": 1})
        late = Goals().tier({"late": 3, "early": 1})
        for solver in SOLVERS.values():
            def times(goals):
                return p.solve(solver(goals=goals)).map()

            first = times(early)
            self.assertNotEqual(first, times(late))
            self.assertEqual(first, times(early.tier({"late": 100})))
            with self.assertRaises(ValueError):
                times(early.tier({"chain": 2}))
        with self.assertRaises(ValueError):
            p.solve(Solver.shared(goals=early, weights=[("late", 1, 1)]))
        with self.assertRaises(Stalled):
            p.solve(Solver.pluto(goals=early, max_coefficient=0))

    def test_band_goals(self):
        p = Problem.parse("domain={A[i];B[i]}\ndata={A[i]->B[i]}")
        goals = Goals().parallel({"data": 2}).tie_break(["B", "A"])
        self.assertEqual([band.coincident for band in p.solve("shared").bands()], [[True]])
        fused = p.solve(Solver.pluto(goals=goals))
        self.assertEqual([band.coincident for band in fused.bands()], [[True]])
        split = Solver.pluto(goals=goals, fusion="separate")
        bands = p.solve(split).bands()
        self.assertEqual([band.levels for band in bands], [range(1), range(1, 2)])
        self.assertEqual([band.coincident for band in bands], [[False], [True]])
        lifetime = p.solve(Solver.pluto(goals=Goals().lifetime({"data": 1})))
        self.assertEqual(fused.map(), lifetime.map())
        with self.assertRaises(ValueError):
            Solver.pluto(fusion="unrecognized")

    def test_lowering(self):
        p = Problem.parse("domain=[N]->{A[i]:0<=i<N;B[i]:0<=i<N;C[i]:10<=i<15}")
        result = p.solve("shared")
        whole = Shape().form(Loops.all(), Form.whole())
        for lower in (result.rust, result.loops):
            cut = lower(context={"N": 5})
            self.assertEqual(lower(context=Set("[N]->{:N=5}")), cut)
            self.assertNotEqual(lower(context={"N": 5}, shape=whole), cut)
            with self.assertRaises(ValueError):
                lower(context=Set("{[i]}"))
        self.assertIn("pub fn run", result.rust(shape=whole))

    def test_request(self):
        p = Problem.parse("domain={A[i]}\nedge={A[i]->A[i+1]}")
        ctx = Context(2)
        req = Request(context=ctx)
        self.assertEqual(req.run(p.solve).map(), p.solve().map())
        self.assertGreater(req.stats["distances"], 0)
        with self.assertRaises(ValueError):
            req.run(p.solve)
        with self.assertRaises(Limit):
            Request(limit=0).run(p.solve)
        with self.assertRaises(Deadline):
            Request(timeout_ms=0).run(p.solve)
        cancelled = Request(context=ctx)
        cancelled.cancel()
        with self.assertRaises(Cancelled):
            cancelled.run(p.solve)

    def test_private_context(self):
        with self.assertRaises(ValueError):
            Context(0)
        problem = Problem.parse("domain = { A[i]; B[i] }\nedge = { A[i] -> B[i] }")
        ctx = Context(2)
        self.assertEqual(ctx.workers, 2)
        for solver in SOLVERS:
            pooled = Request(context=ctx).run(lambda: problem.solve(solver))
            self.assertEqual(pooled.map(), problem.solve(solver).map())

    def test_masks_and_bulk_union(self):
        b = Builder()
        i, k = Expr("i"), Expr("k")
        evens = b.exists(["k"]).set(("A", [i]), [i == 2 * k, ~((i < 0) | (i > 8))])
        self.assertEqual(
            evens, Set.union_all([b.set(("A", [v])) for v in range(0, 10, 2)])
        )
        rule = b.relation(("A", [i]), ("B", [i.max(0).min(5)]), [(0 <= i) & (i < 8)])
        self.assertEqual(
            Relation.union_all([rule, rule]).range(), Set("{ B[i] : 0<=i<=5 }")
        )

    def test_concurrent_batches_share_immutable_inputs(self):
        pieces = [Set(f"[N] -> {{ A{i}[j] : 0<=j<N }}") for i in range(129)]
        mask = Set.union_all([Set(f"[K] -> {{ A{i}[K] }}") for i in range(129)])

        def intersect(size):
            return Set.union_all(pieces[:size]) & mask

        sizes = (127, 128, 129)
        with ThreadPoolExecutor(max_workers=2) as pool:
            for size, result in zip(sizes, pool.map(intersect, sizes)):
                self.assertEqual(result.parameters, ["K", "N"])
                self.assertEqual(
                    result.points({"N": 3, "K": 1}),
                    [(name, [1]) for name in sorted(f"A{i}" for i in range(size))],
                )
        self.assertEqual(pieces[0].parameters, ["N"])
        self.assertEqual(mask.parameters, ["K"])

    def test_symbolic_aggregates(self):
        s = Set("[n] -> { [i,j] : 0<=j<=i<n }")
        card = s.cardinality(budget=64)
        self.assertEqual(card({"n": 10**15}), 10**15 * (10**15 + 1) // 2)
        self.assertEqual(card({"n": -1}), 0)
        self.assertEqual(len(card.pieces()), 1)
        self.assertEqual(s.moment([1])({"n": 3}), 4)
        self.assertEqual(s.histogram(1, {"n": 3}), [([0], 3), ([1], 2), ([2], 1)])
        self.assertEqual(
            s.assuming(Set("[n] -> { : n <= 5 }")).cardinality().maximum(), 15
        )
        with self.assertRaises(Unbounded):
            card.maximum()
        with self.assertRaises(Limit):
            s.cardinality(budget=0)
        bounds = s.bounds(1)
        self.assertEqual(bounds({"n": 10**40}), (0, 10**40 - 1))
        self.assertIsNone(bounds({"n": 0}))
        self.assertEqual(Set("{ A[i] : i >= 0 }").bounds(0)(), (0, None))
        several = Set("{ A[0]; B[2] }").bounds(0)
        with self.assertRaises(ValueError):
            several()
        self.assertEqual(several(name="B"), (2, 2))

    def test_coordinates_cross_the_signed_machine_range(self):
        values = [-(2**180), -(2**63), 0, 2**63 - 1, 2**63, 2**180]
        points = Builder().set(("X", values))
        point = ("X", values)
        self.assertEqual(points.points(), [point])
        self.assertEqual(points.identity().pairs(), [(point, point)])

    def test_reused_rules_keep_their_own_domain(self):
        pairs = Relation("{ A[i] -> A[i-1] }")
        rule = Rule.before("order", pairs)
        domains = [Set(f"{{ A[i]:{start}<=i<{start + 4} }}") for start in (0, 8)]
        problems = [Problem(domain, [rule]) for domain in domains]
        for domain, problem in zip(domains, problems):
            result = problem.solve().map()
            self.assertEqual(result.domain(), domain)
            fresh = Problem(domain, [Rule.before("order", pairs)]).solve()
            self.assertEqual(result, fresh.map())

    def test_interchange_and_arithmetic(self):
        b = Builder(["p2", "p10", "p1"])
        i = Expr("i")
        r = b.relation(("A", [i]), ("M", [(3 * i - 1) // 5, -i % 7, 2**200]))
        parsed = Relation(f"{{ A[i] -> M[floor((3*i-1)/5), (-i)%7, {2**200}] }}")
        self.assertEqual(r, parsed)
        self.assertEqual(Relation(str(r)).parameters, ["p1", "p10", "p2"])
        self.assertEqual(Set("{ [i] : 0<=i<=1 }").count(), 2)
        with self.assertRaises(ValueError):
            b.set(("X", [i]), [i == Expr("typo")])
        self.assertEqual(Relation("{ A[i] -> [NaN]; B[0] -> [1] }"), Relation("{ B[0] -> [1] }"))
        with self.assertRaises(ValueError):
            Relation("{ A[i] -> [NaN : i >] }")

    def test_hull_and_signed_cones(self):
        sparse = Set("[n]->{T[i]:0<=i<=10 and i%4=1}")
        self.assertEqual(sparse.integer_hull(), Set("{T[i]:1<=i<=9}"))
        self.assertEqual(sparse.integer_hull().parameters, ["n"])
        edge = Relation("{A[0]->B[1];A[6]->B[7]}")
        line = Relation("{A[i]->B[i+1]:0<=i<=6}")
        self.assertEqual(edge.integer_hull(), line)
        pyramid = Set("[N]->{[i,j,k]:i>=0 and j>=0 and k>=0 and i+j+1000003k<=N}")
        size = pyramid.cardinality(budget=64)
        self.assertEqual(size({"N": 1000003}), 1000004 * 1000005 // 2 + 1)
        self.assertEqual(size({"N": -1}), 0)

    def test_reachability_and_minimum(self):
        r = Relation("{ A[i] -> A[i+2] : 0<=i<=8 }")
        closure = r.closure()
        self.assertTrue(closure.is_exact)
        self.assertIs(closure.relation, closure.relation)
        retained = closure.relation
        self.assertEqual(retained.parameters, r.parameters)
        self.assertTrue(r.power(2) <= closure.relation)
        self.assertEqual(closure.relation.lex_min(), r)
        self.assertEqual(r.then(r.reverse()).domain(), r.domain())
        self.assertEqual(r.lex_max().range().points(limit=10)[0], ("A", [2]))
