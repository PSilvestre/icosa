"""Run an editor cell and collect text, figures and bounded schedule views."""

import io
from contextlib import redirect_stderr, redirect_stdout

import icosa as ic


def _name(point):
    return point[0] + str(point[1])


def execute(source):
    text = io.StringIO()
    result = {"figures": [], "rows": []}

    def show(figure):
        result["figures"].append(figure.svg())

    def show_order(edges, clock):
        if not clock.is_single_valued():
            raise ValueError("Each operation needs one time.")
        times = {_name(point): t for point, (_, [t]) in clock.pairs(limit=128)}
        for a, b in edges.pairs(limit=128):
            start = times[_name(a)]
            end = times[_name(b)]
            result["rows"].append(
                [_name(a), _name(b), str(start), str(end), str(end - start)]
            )

    def show_tree(schedule):
        entries = [entry for group in schedule.groups() for entry in group.entries]
        events = sorted(
            schedule.map().pairs(limit=128), key=lambda pair: pair[1][1]
        )
        result["tree"] = {
            "events": [[_name(p), list(map(str, time))] for p, (_, time) in events],
            "unordered": sorted(
                {
                    d
                    for _, _, _, flags in entries
                    for d, flag in enumerate(flags)
                    if flag
                }
            ),
            "branches": sorted({d for _, levels, _, _ in entries for d in levels}),
            "edges": [
                [_name(a), _name(b)] for a, b in schedule.order().pairs(limit=8192)
            ],
        }

    def compare(problem, *solvers):
        comparisons = []
        for solver in solvers:
            schedule = problem.solve(solver)
            problem.check(schedule)
            pairs = schedule.map().pairs(limit=128)
            flags = [flag for band in schedule.bands() for flag in band.coincident]
            comparisons.append(
                {
                    "name": str(solver),
                    "times": [
                        [_name(p), list(map(str, time))] for p, (_, time) in pairs
                    ],
                    "parallel": flags or None,
                }
            )
        result["comparison"] = comparisons

    scope = {
        "ic": ic,
        "show": show,
        "show_order": show_order,
        "show_tree": show_tree,
        "compare": compare,
    }
    with redirect_stdout(text), redirect_stderr(text):
        exec(compile(source, "playground.py", "exec"), scope)
    result["text"] = text.getvalue()
    return result
