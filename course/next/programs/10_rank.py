"""Rank two schedules by their memory.

Raise the capacity to 128 bytes. Does the schedule with the smaller peak still win?
"""

import json

p = ic.Problem.parse("""
domain = { W[i] : 0 <= i < 8; R[i] : 0 <= i < 8 }
flow   = { W[i] -> R[i] }
""")
case = json.loads(ic.Case(p, "shared").to_json())
schedules = {
    "separate": "{ W[i] -> [0,i] : 0 <= i < 8; R[i] -> [1,i] : 0 <= i < 8 }",
    "fused": "{ W[i] -> [i,0] : 0 <= i < 8; R[i] -> [i,1] : 0 <= i < 8 }",
}
report = json.loads(ic.rank(json.dumps({
    "format": 1,
    "icosa": case["icosa"],
    "problem": case["problem"],
    "context": "{ [] }",
    "machine": "symbolic",
    "storage": {
        "values": "{ X[i] : 0 <= i < 8 }",
        "acquires": "{ W[i] -> X[i] : 0 <= i < 8 }",
        "holds": "{ R[i] -> X[i] : 0 <= i < 8 }",
        "backing": "{ X[i] -> X[i] : 0 <= i < 8 }",
        "bytes": "{ X[i] -> [16] : 0 <= i < 8 }",
        "pools": [{
            "name": "ram",
            "allocations": "{ X[i] : 0 <= i < 8 }",
            "capacity": "16",
        }],
    },
    "tiers": [{"worst": {"peak": "ram"}}],
    "request_limit": None,
    "workspace_limit": None,
    "call": {"rank": {"candidates": [
        {"name": name, "source": {"schedule_map": times}}
        for name, times in schedules.items()
    ]}},
})))
for candidate in report["candidates"]:
    print(candidate["name"], "peak", candidate["scores"][0], "excess", candidate["excess"])
print("Winner", report["winner"])
