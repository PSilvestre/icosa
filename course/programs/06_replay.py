"""Save a failed solve and run it again.

A case stores the problem, the solver and the limits. Allow the slope -1 and run it again.
"""

p = ic.Problem.parse("""
domain = { U[i] : 0 <= i < 4 }
prev   = { U[i] -> U[i-1] }
""")
solver = ic.Solver.shared(coefficients=[[1]])
case = ic.Case(p, solver, limit=10000)
saved = ic.Case.from_json(case.to_json())
request = saved.request(explain=True)
try:
    schedule = request.run(lambda: saved.problem.solve(saved.solver))
    show(schedule.plot())
except ic.Exhausted as error:
    print(error)
print(request.explanation["outcome"])
print(case.to_json())
