"""Reproduce the naming controls with an installed Icosa wheel."""

import itertools
import json
import random

from icosa import Goals, Problem, Request, Solver


def solve(text, priority, request):
    """Solve under a tie order. The request also covers the exported map."""
    problem = Problem.parse(text)
    solver = Solver.pluto(goals=Goals().tie_break(list(priority)))
    return problem, request.run(lambda: problem.solve(solver).schedule_map)


def measure(case, text, priority):
    request = Request()
    _, clock = solve(text, priority, request)
    assert clock.is_injective()
    print(json.dumps({"case": case, "priority": priority, **request.stats}), flush=True)


def chain(names, *, reverse=False):
    domains = [f"{n}[i,j,k]:0<=i,j,k<4" for n in names]
    edges = [f"{a}[i,j,k]->{b}[i,j,k]" for a, b in itertools.pairwise(names)]
    near = [edge.replace("->", "~") for edge in edges]
    near.append(f"{names[0]}[0,0,0]~{names[1]}[2,2,2]")
    return "".join(
        name + " = { " + "; ".join(reversed(rows) if reverse else rows) + " }\n"
        for name, rows in (("domain", domains), ("data", edges), ("reuse", near))
    )


WINDOW = """domain={A[t]:0<=t<8; B[i]:0<=i<5; C[i,j]:0<=i<5 and 0<=j<4; D[i,j]:0<=i<5 and 0<=j<4; E[i,j]:0<=i<5 and 0<=j<4}
data={A[i+j]->E[i,j]; C[i,j]->D[i,j]; D[i,3]->B[i]; D[i,j]->D[i,j+1]; E[i,j]->C[i,j]}
near={A[i+j]~E[i,j]; C[i,j]~D[i,j]; D[i,3]~B[i]; D[i,j]~D[i,j+1]; E[i,j]~C[i,j]}
"""


def orderings():
    for permutation in itertools.permutations("ABCDE"):
        labels = "".join(permutation)
        yield "tie", WINDOW, labels
        rename = str.maketrans("ABCDE", labels)
        yield "rename", WINDOW.translate(rename), "ACEDB".translate(rename)
        yield "pipeline", chain(labels), labels


if __name__ == "__main__":
    for case in orderings():
        measure(*case)

    names = "ABCDEF"
    rng = random.Random(301)
    orders = [names[i:] + names[:i] for i in range(len(names))]
    orders.extend([order[::-1] for order in orders])
    orders.extend("".join(rng.sample(names, len(names))) for _ in range(12))
    for order in dict.fromkeys(orders):
        measure("chain", chain(order), order)
