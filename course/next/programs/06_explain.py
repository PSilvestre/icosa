"""Explain a search.

Change `shared` to `pluto`. Compare the outcome and the pairs that keep a loop serial.
"""

p = ic.Problem.parse("""
domain = { U[i] : 0 <= i < 4 }
prev   = { U[i] -> U[i-1] }
""")
solver = "shared"
report = p.explain(solver)
print(solver, report["outcome"])
for step in report["attempts"]:
    print(step["strategy"], step["outcome"])
    if step["reason"]:
        print(step["reason"])
for edge in report["carried"]:
    print(edge["rule"], edge["before"], "before", edge["after"])
if report["outcome"] == "checked":
    show(p.solve(solver).plot())
elif solver == "shared":
    show(p.diagnose_family().plot())
