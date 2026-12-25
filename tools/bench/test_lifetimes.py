"""Run with python3 -m unittest discover -s tools/bench."""

import unittest

from lifetimes import analyze


class Lifetimes(unittest.TestCase):
    def test_locality_counts_each_pair_in_either_direction(self):
        a, b, c = [(name, ()) for name in "ABC"]
        report = analyze([a, b, c], [], [], [(c, a), (b, c), (c, c)])
        self.assertEqual(report["near_pairs"], 3)
        self.assertEqual(report["mean_near_steps"], 1)
        self.assertEqual(report["max_near_steps"], 2)
        self.assertIsNone(analyze([], [], [])["mean_near_steps"])

    def test_release_after_each_read(self):
        a, b = ("P", (0,)), ("P", (1,))
        x, y = ("R", (0,)), ("R", (1,))
        f, g = ("F", (0,)), ("F", (1,))
        pairs = [(a, x), (x, f), (b, y), (y, g)]
        allocations = [(a, f, 4), (b, g, 6)]
        late = analyze([a, x, b, y, f, g], pairs, allocations)
        early = analyze([a, x, f, b, y, g], pairs, allocations)
        self.assertEqual(late["peak_bytes"], 10)
        self.assertEqual(late["peak_at"], b)
        self.assertEqual(late["peak_by_producer"], {"P": 10})
        self.assertEqual(late["eager_peak_bytes"], early["peak_bytes"])
        self.assertEqual(early["peak_bytes"], 6)
        self.assertEqual(late["delayed_byte_steps"], 8)
        self.assertEqual(early["delayed_releases"], 0)
        self.assertIsNone(early["worst_release"])

    def test_view_release_and_transfer_wait(self):
        a, b, wait, c, f, g, h = [(name, ()) for name in "ABWCfgh"]
        report = analyze(
            [a, b, wait, c, f, g, h],
            [(f, g), (wait, f), (b, g), (c, h)],
            [(a, f, 1), (b, g, 9), (c, h, 4)],
        )
        self.assertEqual(report["peak_bytes"], 14)
        self.assertEqual(report["eager_peak_bytes"], 10)
        self.assertEqual(report["delay_by_producer"], {"A": 1, "B": 9})
        self.assertEqual(report["delayed_releases"], 2)
        self.assertEqual(report["worst_release"], g)

    def test_shared_endpoints_count_acquires_before_releases(self):
        a, b, c, f = [(name, ()) for name in "ABCf"]
        report = analyze([a, b, c, f], [], [(a, b, 3), (b, b, 1), (a, f, 7), (b, f, 4)])
        self.assertEqual(report["peak_by_producer"], {"A": 10, "B": 5})
        self.assertEqual(report["eager_peak_bytes"], 15)
        self.assertEqual(report["delayed_releases"], 1)
        self.assertEqual(report["delayed_byte_steps"], 11)

    def test_empty_and_invalid_inputs(self):
        self.assertEqual(analyze([], [], [])["peak_bytes"], 0)
        a, f = ("A", ()), ("F", ())
        for events, pairs, allocations in [
            ([a, a], [], []),
            ([a], [(a, f)], []),
            ([a, f], [(f, a)], []),
            ([a, f], [(a, a)], []),
            ([a], [], [(a, f, 1)]),
            ([f, a], [], [(a, f, 1)]),
            ([a, f], [], [(a, f, -1)]),
            ([a, f], [], [(a, f, 0.5)]),
        ]:
            with (
                self.subTest(events=events, pairs=pairs, allocations=allocations),
                self.assertRaises(ValueError),
            ):
                analyze(events, pairs, allocations)
