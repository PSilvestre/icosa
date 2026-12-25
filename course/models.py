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
        "format": 1,
        "icosa": case["icosa"],
        "problem": case["problem"],
        "context": "[N] -> { [] : 1<=N<=4 }",
        "machine": {
            "serial": {
                "limit": 32,
                "costs": {},
                "slots": {
                    "budget": str(capacity),
                    "outputs": [
                        {
                            "producer": "W",
                            "bytes": {"linear": ["0", [["N", "16"]]]},
                            "reads": ["flow"],
                        }
                    ],
                },
            }
        },
        "storage": None,
        "tiers": [{"worst": "slot_peak"}, {"worst": "slot_reserved"}],
        "request_limit": None,
        "workspace_limit": None,
        "call": {
            "rank": {
                "candidates": [{"name": "all", "source": {"family": case["solver"]["shared"]}}]
            }
        },
    }


def fusion(attempts):
    """Improve a two-pass scan over eight private allocations."""
    values = "{ X[i] : 0<=i<8 }"
    case = json.loads(ic.Case(_producer(8), "shared").json())
    return {
        "format": 1,
        "icosa": case["icosa"],
        "problem": case["problem"],
        "context": "{[]}",
        "machine": "symbolic",
        "storage": {
            "values": values,
            "acquires": "{W[i]->X[i]:0<=i<8}",
            "holds": "{R[i]->X[i]:0<=i<8}",
            "backing": "{X[i]->X[i]:0<=i<8}",
            "bytes": "{X[i]->[16]:0<=i<8}",
            "pools": [{"name": "ram", "allocations": values, "capacity": "16"}],
        },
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
    result = json.loads(ic.rank(json.dumps(bounded(capacity))))
    best = min(result["candidates"], key=lambda c: (int(c["excess"]), *map(int, c["scores"])))
    reserved = int(best["scores"][1])
    if result["winner"] is None:
        return reserved, None
    clock = ic.Relation(best["schedule_map"])
    _producer().check(clock)
    return reserved, clock
