"""Find a cycle.

Remove the rule `wrap`. Can the solver now put every instance after its predecessor?
"""

p = ic.Problem.parse("""
domain = { U[i] : 0 <= i < 4 }
prev   = { U[i] -> U[i-1] }
wrap   = { U[0] -> U[3] }
""")
conflict = p.diagnose_cycle()
if conflict:
    print("Cycle through", *conflict.rules)
    show(conflict.plot())
else:
    schedule = p.solve()
    print(schedule.loops())
    show(schedule.plot())
