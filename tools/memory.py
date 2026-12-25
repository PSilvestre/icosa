"""Check live bytes and buffer sharing on all labeled four-node DAGs."""

from itertools import permutations

from icosa import Expr, MemoryBudgetExceeded, Problem

SIZES = {"A": 8, "B": 3, "C": 1, "D": 5}


def graphs():
    # Every DAG is a subset of the forward edges of some total order.
    orders = {}
    for order in permutations(SIZES):
        forward = [(a, b) for i, a in enumerate(order) for b in order[i + 1:]]
        for mask in range(1 << len(forward)):
            edges = frozenset(e for i, e in enumerate(forward) if mask & (1 << i))
            orders.setdefault(edges, []).append(order)
    return orders


def live(order, edges):
    # At event i an earlier value is live if a reader is still to execute.
    for i, event in enumerate(order):
        yield {event} | {a for a, b in edges if a in order[:i] and b in order[i:]}


def peak(order, edges):
    return max(sum(SIZES[a] for a in group) for group in live(order, edges))


def validate(plan, edges, orders, scale=1):
    events = [(a, slot) for step in plan.steps for (a, _), slot in step]
    order = tuple(a for a, _ in events)
    slots = dict(events)
    assert order in orders
    assert plan.peak_bytes == peak(order, edges) * scale
    assert plan.reserved_bytes == sum(plan.capacities) >= plan.peak_bytes
    assert all(plan.capacities[slot] >= SIZES[a] * scale for a, slot in events)
    for group in live(order, edges):
        assert len({slots[a] for a in group}) == len(group)


def check(edges, orders):
    source = "domain={A[]; B[]; C[]; D[]}"
    if edges:
        source += "\nread={" + ";".join(f"{a}[]->{b}[]" for a, b in sorted(edges)) + "}"
    problem = Problem.parse(source)
    producers = {a for a, _ in edges}
    buffers = {a: (n, ["read"] if a in producers else []) for a, n in SIZES.items()}
    plan = problem.memory_plan(buffers)
    validate(plan, edges, orders)
    baseline = peak(min(orders), edges)
    optimum = min(peak(o, edges) for o in orders)
    assert optimum <= plan.peak_bytes <= baseline
    # Vary the cap across the feasibility boundary and scale every size.
    symbolic = {a: (Expr("width") * n, reads) for a, (n, reads) in buffers.items()}
    fitted = False
    for cap in range(optimum - 1, plan.reserved_bytes + 1):
        try:
            out = problem.memory_plan(symbolic, {"width": 4}, budget_bytes=4 * cap)
        except MemoryBudgetExceeded:
            assert not fitted and cap < plan.reserved_bytes
            continue
        fitted = True
        validate(out, edges, orders, 4)
        assert 4 * optimum <= out.reserved_bytes <= 4 * cap
    assert out.peak_bytes == 4 * plan.peak_bytes
    return baseline, plan.peak_bytes, optimum


if __name__ == "__main__":
    results = [check(edges, orders) for edges, orders in graphs().items()]
    print("graphs", len(results))
    print("improved", sum(p < b for b, p, _ in results))
    print("optimal", sum(p == o for _, p, o in results))
    print("largest excess over optimum", max(p - o for _, p, o in results))
