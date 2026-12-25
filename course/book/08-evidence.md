A compiler rejects a loop order. Should we move one operation, change the solver, spend more time searching, or repair contradictory rules?

## 22 · Why did the schedule fail?

Extend the chain to four updates. First repair the forward clock by changing its slope. Then add a required edge from U[0] to U[3] and follow it around the chain. Which failure can a new clock fix?

```python
work = ic.Set("{ U[i] : 0<=i<4 }")
prev = ic.Relation("{ U[i]->U[i-1] : 1<=i<4 }")
p = ic.Problem(work, [ic.Rule.before("prev", prev)])
clock = ic.Relation("{ U[i]->[i] : 0<=i<4 }")
try:
    p.check(clock)
    print("Every edge goes forward.")
except ic.Violation as error:
    print("Failed rule", error.rule)
show_order(prev, clock)
```

### Can changing the slope fix a closing edge from U[0] to U[3]?

No. Following the required arrows gives t(3) < t(2) < t(1) < t(0) < t(3). A **cycle** rules out every strict order for these instances. Changing the clock output to [−i] fixes the open chain. Adding the closing edge defeats even that clock. The two failures require different repairs.

## 31 · Read a solver’s account of its search

Save a successful Pluto request as JSON and run it again. Change just the solver, then just the work limit. Compare the two new reports with the original and identify which assumption you would change next.

```python
from models import replay
p = ic.Problem.parse("""
domain={U[i]:0<=i<4}
prev={U[i]->U[i-1]}
""")
case = ic.Case(p, "pluto", limit=10000)
saved = ic.Case.from_json(case.to_json())
report = replay(saved)
print(report["solver"], report["outcome"])
for step in report["attempts"]:
    print(step["strategy"], step["work"], step["outcome"])
    if step["reason"]:
        print(step["reason"])
```

### Does spending more work always fix a failed search?

Change `pluto` to `shared`. A larger work limit cannot make the permitted forward slopes into negative ones. Restore Pluto and set the limit to zero. This time restoring the budget matters. The notebook adds a stalled search and an independent cycle query.

## 32 · Find the input that closes the ring

Ask for one failing input, then look for the smallest failure by inspecting the guard. Move its threshold and try again. Which part of the reasoning depends on the witness, and which part depends on the formula?

```python
p = ic.Problem.parse("""
domain=[N]->{U[i]:0<=i<N}
prev=[N]->{U[i]->U[i-1]}
wrap=[N]->{U[0]->U[N-1]:N>=3}
""")
result = p.analyze_cycle()
print(result.kind, result.parameters)
if result.kind == "cycle":
    small = result.problem()
    show(small.diagnose_cycle().plot())
```

### Is the reported input necessarily the smallest failing size?

A witness establishes existence. Here the guard gives a separate proof of minimality. At N = 3 the first closing edge completes the path, and for smaller sizes it is absent. Bind N to 2 with `p.analyze_cycle({"N": 2})` to check that case.
