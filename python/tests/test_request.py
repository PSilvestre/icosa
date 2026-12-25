import os
import signal
import sys
import threading
import unittest
from concurrent.futures import ThreadPoolExecutor

from icosa import (
    Cancelled,
    Case,
    Context,
    Deadline,
    Limit,
    Problem,
    Relation,
    Request,
    Set,
    Stalled,
)


def algebra():
    a, b = Set("{A[i]:0<=i<=5}"), Set("{A[i]:0<=i<=3}")
    step = Relation("{A[i]->A[i+1]}")
    return (
        a - b == Set("{A[i]:4<=i<=5}"),
        b <= a,
        (a & b).is_empty(),
        step.then(step).image(b).points(),
    )


@unittest.skipIf(sys.platform in ("win32", "emscripten"), "needs a signal from os.kill")
class Interrupts(unittest.TestCase):
    def interrupt(self, operation):
        """Send Ctrl-C soon after `operation` starts, which must not return by itself."""
        finished = []
        timer = threading.Timer(0.1, os.kill, (os.getpid(), signal.SIGINT))
        with self.assertRaises(KeyboardInterrupt):
            timer.start()
            operation()
            finished.append(True)
            timer.join()
        self.assertEqual(finished, [])

    def test_ctrl_c_stops_one_long_call(self):
        grid = Set("{A[i,j]:0<=i<1000000 and 0<=j<1000000}")
        self.interrupt(lambda: grid.points(limit=10**12))
        self.assertEqual(Set("{A[0]}").count(), 1)

    def test_ctrl_c_cancels_a_request_with_a_context(self):
        def repeat():
            while True:
                Set("{A[i]:0<=i<4}")

        request = Request(context=Context(1))
        self.interrupt(lambda: request.run(repeat))

    def test_repeated_signals_raise_once(self):
        stop = threading.Event()

        def ignore():
            while not stop.is_set():
                try:
                    Set("{A[i]:0<=i<4}")
                except Cancelled:
                    pass

        request = Request(context=Context(1))
        timers = [
            threading.Timer(delay, os.kill, (os.getpid(), signal.SIGINT)) for delay in (0.1, 0.2)
        ]
        timers.append(threading.Timer(0.4, stop.set))
        with self.assertRaises(KeyboardInterrupt):
            for timer in timers:
                timer.start()
            request.run(ignore)
        self.assertEqual(Set("{A[0]}").count(), 1)

    def test_the_last_signal_decides_the_exception(self):
        def leave(*_):
            raise SystemExit(3)

        previous = signal.signal(signal.SIGTERM, leave)
        self.addCleanup(signal.signal, signal.SIGTERM, previous)
        stop = threading.Event()

        def ignore():
            while not stop.is_set():
                try:
                    Set("{A[i]:0<=i<4}")
                except Cancelled:
                    pass

        timers = [
            threading.Timer(delay, os.kill, (os.getpid(), number))
            for delay, number in ((0.1, signal.SIGINT), (0.3, signal.SIGTERM))
        ]
        timers.append(threading.Timer(0.5, stop.set))
        with self.assertRaises(SystemExit):
            for timer in timers:
                timer.start()
            Request(context=Context(1)).run(ignore)

    def test_a_handler_that_returns_lets_the_call_finish(self):
        seen = []
        previous = signal.signal(signal.SIGINT, lambda *_: seen.append(True))
        self.addCleanup(signal.signal, signal.SIGINT, previous)

        def wait():
            while not seen:
                Set("{A[i]:0<=i<4}")
            return 7

        threading.Timer(0.1, os.kill, (os.getpid(), signal.SIGINT)).start()
        self.assertEqual(Request(context=Context(1)).run(wait), 7)


class RequestRun(unittest.TestCase):
    def test_operators_and_queries_share_one_hard_limit(self):
        expected = (True, True, False, [("A", [i]) for i in range(2, 6)])
        probe = Request()
        self.assertEqual(probe.run(algebra), expected)
        total = probe.stats["total"]
        self.assertGreater(probe.stats["parse"], 0)
        self.assertGreater(total, probe.stats["parse"])
        short = Request(limit=total - 1)
        with self.assertRaises(Limit):
            short.run(algebra)
        self.assertEqual(short.stats["total"], total - 1)

    def test_an_exhausted_limit_survives_a_swallowed_error(self):
        def swallow():
            try:
                return Set("{A[]}")
            except Limit:
                return None

        request = Request(limit=0)
        with self.assertRaises(Limit):
            request.run(swallow)

    def test_local_allowance_stays_inside_the_hard_limit(self):
        a = Set("{A[i]:0<=i<=5}").prepare_comparison(budget=0)
        b = Set("{A[i]:0<=i<=3}").prepare_comparison(budget=0)
        request = Request()
        answers = request.run(
            lambda: (a.try_is_subset(b, budget=0), a.try_is_subset(b, budget=100))
        )
        self.assertEqual(answers, (None, False))
        self.assertGreater(request.stats["total"], 0)
        with self.assertRaises(Limit):
            Request(limit=0).run(lambda: a.try_is_subset(b, budget=0))

    def test_requests_run_once_and_cannot_nest(self):
        outer, inner = Request(), Request()
        with self.assertRaises(ValueError):
            outer.run(lambda: inner.run(lambda: None))
        with self.assertRaises(ValueError):
            outer.run(lambda: None)
        self.assertEqual(inner.run(lambda: "still fresh"), "still fresh")
        with self.assertRaises(ValueError):
            inner.run(lambda: None)
        case = Case(Problem.parse("domain={A[]}"))
        with self.assertRaises(ValueError):
            Request().run(case.solve)
        self.assertEqual(case.solve().map().domain(), Set("{A[]}"))

    def test_operation_exceptions_propagate_unchanged(self):
        failure = KeyError("missing")

        def fail():
            request.cancel()
            raise failure

        request = Request()
        with self.assertRaises(KeyError) as raised:
            request.run(fail)
        self.assertIs(raised.exception, failure)
        with self.assertRaises(TypeError):
            Request().run(lambda unexpected: None)

    def test_cancellation_and_deadline(self):
        calls = []
        cancelled = Request()
        cancelled.cancel()
        with self.assertRaises(Cancelled):
            cancelled.run(lambda: calls.append("cancelled"))
        with self.assertRaises(Deadline):
            Request(timeout_ms=0).run(lambda: calls.append("deadline"))
        self.assertEqual(calls, [])

        def cancel(request, then):
            request.cancel()
            return then()

        nested = Request()
        with self.assertRaises(Cancelled):
            nested.run(lambda: cancel(nested, lambda: Set("{A[]}")))
        returned = Request()
        with self.assertRaises(Cancelled):
            returned.run(lambda: cancel(returned, lambda: 1))

    def test_only_the_calling_thread_inherits_the_request(self):
        def elsewhere():
            with ThreadPoolExecutor(1) as pool:
                return pool.submit(lambda: Set("{A[]}").is_empty()).result()

        request = Request(limit=0)
        self.assertIs(request.run(elsewhere), False)
        self.assertEqual(request.stats["total"], 0)

    def test_a_context_runs_the_operation_on_its_pool(self):
        problem = Problem.parse("domain={S[i]:0<=i<=5}\nprev={S[i]->S[i-1]}")
        expected = problem.solve().map()
        context = Context(2)
        plain, pooled = Request(explain=True), Request(explain=True, context=context)

        def solve():
            return threading.get_ident(), problem.solve().map()

        for request, elsewhere in [(plain, False), (pooled, True)]:
            thread, times = request.run(solve)
            self.assertEqual(thread != threading.get_ident(), elsewhere)
            self.assertEqual(times, expected)
            self.assertEqual(request.explanation["solver"], "pluto")
            self.assertGreater(request.stats["total"], 0)
        self.assertEqual(pooled.stats, plain.stats)
        self.assertEqual(pooled.explanation, plain.explanation)

    def test_a_request_limits_the_export_of_constraints(self):
        with self.assertRaises(Limit):
            Request(limit=0).run(Set("{A[i]:0<=i<=10}").basic_pieces)

    def test_requests_on_threads_share_a_context(self):
        wide = Set("{" + ";".join(f"S{k}[i,j]:0<=i<50 and i<=j<90" for k in range(400)) + "}")
        grid = Set("{A[i,j]:0<=i<100 and 0<=j<100}")
        context = Context(2)

        def query():
            self.assertFalse((wide & wide).is_empty())
            return len(grid.points(limit=20_000))

        with ThreadPoolExecutor(6) as threads:
            runs = [threads.submit(Request(context=context).run, query) for _ in range(120)]
            self.assertEqual({run.result() for run in runs}, {10_000})

    def test_a_pool_preserves_failures(self):
        context = Context(1)
        failure = KeyError("missing")

        def fail():
            raise failure

        with self.assertRaises(KeyError) as raised:
            Request(context=context).run(fail)
        self.assertIs(raised.exception, failure)
        problem = Problem.parse("domain={A[]}\nagain={A[]->A[]}")
        with self.assertRaises(Limit):
            Request(limit=0, context=context).run(problem.solve)
        request = Request(explain=True, context=context)
        with self.assertRaises(Stalled):
            request.run(problem.solve)
        self.assertEqual(request.explanation["outcome"], "stalled")
        cancelled = Request(context=context)
        cancelled.cancel()
        with self.assertRaises(Cancelled):
            cancelled.run(problem.solve)


if __name__ == "__main__":
    unittest.main()
