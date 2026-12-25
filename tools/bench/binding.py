"""Measure Icosa's installed Python wheel on chains with four instances per statement."""

import itertools
import json
import operator
import platform
import statistics
import timeit
from functools import reduce

from icosa import Builder, Context, Expr, Problem, Relation, Request, Rule, Set


def measure(size, operation, call):
    timer = timeit.Timer(call)
    batch = min(1024, max(1, round(0.005 / timer.timeit(1))))
    samples = [elapsed * 1e6 / batch for elapsed in timer.repeat(9, batch)]
    result = {
        "python": platform.python_version(),
        "size": size,
        "operation": operation,
        "batch": batch,
        "samples_us": samples,
        "median_us": statistics.median(samples),
    }
    print(json.dumps(result), flush=True)


def profile(size, context):
    builder = Builder()
    i = Expr("i")
    names = [f"S{k}" for k in range(size + 1)]
    domain = Set.union_all(
        [builder.set((name, [i]), [0 <= i, i < 4]) for name in names]
    )
    links = list(itertools.pairwise(names))
    endpoints = [((a, [i]), (b, [i])) for a, b in links]
    pieces = [builder.relation(a, b) for a, b in endpoints]
    relation = Relation.union_all(pieces)
    text = str(relation)
    rules = [Rule.before("order", relation), Rule.near("near", relation)]
    problem = Problem(domain, rules)

    def fresh():
        return Relation.union_all(
            [builder.relation((a, [Expr("i")]), (b, [Expr("i")])) for a, b in links]
        )

    def prepared():
        return Relation.union_all([builder.relation(a, b) for a, b in endpoints])

    def schedule():
        return Request(context=context).run(lambda: problem.solve().schedule_map)

    assert (
        Relation(text)
        == prepared()
        == fresh()
        == reduce(operator.or_, pieces)
        == relation
    )
    result = schedule()
    assert result.domain() == domain and result.is_injective()
    bounded = relation.restrict(domain, domain)
    assert len(bounded.pairs()) == size * 4
    measure(size, "parse", lambda: Relation(text))
    measure(size, "serialize", lambda: str(relation))
    measure(size, "fresh", fresh)
    measure(size, "prepared", prepared)
    measure(size, "union_all", lambda: Relation.union_all(pieces))
    measure(size, "union_fold", lambda: reduce(operator.or_, pieces))
    measure(size, "problem", lambda: Problem(domain, rules))
    measure(size, "schedule_map", schedule)
    measure(size, "pairs", bounded.pairs)
    for bits in (8, 128):
        offset = 1 << (bits - 1)
        shifted = builder.relation(("X", [i]), ("Y", [i + offset]), [0 <= i, i < size])
        pairs = shifted.pairs()
        assert len(pairs) == size and all(
            y[0] - x[0] == offset for (_, x), (_, y) in pairs
        )
        measure(size, f"pairs_{bits}", shifted.pairs)


if __name__ == "__main__":
    context = Context(1)
    for size in (4, 32, 128):
        profile(size, context)
