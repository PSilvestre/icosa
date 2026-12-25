"""Objective inputs for the producer and reader experiments."""

import json

import icosa as ic


def _producer(length=None):
    n = "N" if length is None else length
    params = "[N] -> " if length is None else ""
    return ic.Problem.parse(f"""
        domain = {params}{{ W[i] : 0<=i<{n}; R[i] : 0<=i<{n} }}
        flow = {{ W[i] -> R[i] }}
    """)


def bounded(capacity):
    """Search one serial clock across four input sizes, with 16N bytes per output."""
    problem = _producer()
    case = json.loads(ic.Case(problem, "shared").json())
    return {
        "icosa": case["icosa"],
        "problem": case["problem"],
        "context": "[N] -> { [] : 1<=N<=4 }",
        "limit": 32,
        "machine": "serial",
        "layout": {
            "slots": {
                "budget": str(capacity),
                "outputs": [["W", {"linear": ["0", [["N", "16"]]]}, ["flow"]]],
            }
        },
        "costs": {},
        "tiers": [],
        "request_limit": None,
        "workspace_limit": None,
        "call": {"best": {"family": case["solver"]["shared"], "memory_time": None}},
    }


def fusion(attempts):
    """Improve a two-pass scan over eight private allocations."""
    values = "{ X[i] : 0<=i<8 }"
    case = json.loads(ic.Case(_producer(8), "shared").json())
    return {
        "icosa": case["icosa"],
        "problem": case["problem"],
        "context": "{[]}",
        "limit": 128,
        "machine": "symbolic",
        "layout": {
            "pools": {
                "values": values,
                "acquires": "{W[i]->X[i]:0<=i<8}",
                "holds": "{R[i]->X[i]:0<=i<8}",
                "backing": "{X[i]->X[i]:0<=i<8}",
                "bytes": "{X[i]->[16]:0<=i<8}",
                "pools": [{"name": "ram", "allocations": values, "capacity": "16"}],
            }
        },
        "costs": {},
        "tiers": [{"worst": {"peak": "ram"}}],
        "request_limit": None,
        "workspace_limit": None,
        "call": {
            "improve": {
                "seed": {
                    "name": "separate",
                    "source": {
                        "schedule_map": "{W[i]->[0,i]:0<=i<8; R[i]->[1,i]:0<=i<8}"
                    },
                },
                "search": {"attempts": attempts},
            }
        },
    }


def replay(case):
    """Observe this exact request, including unsuccessful searches."""
    request = case.request(explain=True)
    try:
        schedule = request.run(lambda: case.problem.solve(case.solver))
    except (ic.Exhausted, ic.Stalled, ic.BudgetExceeded):
        return request.explanation
    case.problem.check(schedule)
    return request.explanation


def fit(capacity):
    """Report the slot reservation or the smallest pool considered."""
    source = bounded(capacity)
    try:
        result = json.loads(ic.rank(json.dumps(source)))
    except ic.MemoryBudgetExceeded as failure:
        return failure.reserved, None
    problem = _producer()
    clock = ic.Relation(result["schedule_map"])
    problem.check(clock)
    return int(result["summary"]["slots"]["reserved_bytes"]), clock
