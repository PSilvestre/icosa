Track the lifetime of a photograph from decode to final use. Compare legal schedules under a hard memory cap and decide when recomputing a value is worthwhile.

## 16 · Work backwards from a requested pixel

Start at an interior output and trace two stages backwards. Then request a pixel at the boundary. The read formulas mention negative indices there. Find the set that keeps them out of the result.

```python
pixel = 3
work = ic.Set(
    "{ X[i]:0<=i<8; Mid[i]:0<=i<8; Out[i]:0<=i<8 }"
)
reads = ic.Relation("""{
    Out[i]->Mid[j]:i-1<=j<=i+1;
    Mid[i]->X[j]:i-1<=j<=i+1
}""")
seed = ic.Set(f"{{ Out[{pixel}] }}")
needed = ic.Demand(work, reads).solve(seed)
print(needed.points.points())
show(needed.points.plot())
```

### What is the input footprint of Out[0]?

Only Mid[0] and Mid[1] exist in its neighbourhood. Together they need X[0] through X[2]. Padding or wrapping at the boundary would change the read relation.

## 17 · Keep a safe cover when proof runs out

Request only Sum[3] and give the local solver no work. Find an input that survives because a later sum might still be needed. Repeat with a budget of 65536. Distinguish the safety of each answer from its precision.

```python
budget = 0
d = ic.Set("{ Sum[i]:0<=i<8; X[i]:0<=i<8 }")
r = ic.Relation(
    "{ Sum[i]->Sum[i-1]; Sum[i]->X[i]:i%2=0 }"
)
plan = ic.Demand(d, r).solve(
    ic.Set("{ Sum[3] }"), budget=budget
)
print(plan.status("Sum"), plan.status("X"))
show(plan.points.plot())
```

### Why can X[6] survive even though Sum[3] never reads it?

The fallback keeps Sum[6], which reads X[6]. Raise the local budget to 65536. The proof of the shorter prefix removes both points. A separate enclosing request limit can instead abort the operation.

## 18 · Measure a live range

Vary the queue depth `k` from one to four. The fill and space rules regulate admission. Only the read rule describes a use of the pixels. Explain why the memory calculation singles out that rule.

```python
k = 2
p = ic.Problem.parse(f"""
domain={{D[i]:0<=i<4; R[i]:0<=i<4}}
order={{D[i]->D[i+1]; R[i]->R[i+1]}}
read={{D[i]->R[i]}}
fill={{D[i+{k-1}]->R[i]}}
space={{R[i]->D[i+{k}]}}
""")
memory = p.linearize().memory({"D": (128 << 20, ["read"])})
print(memory.peak_bytes >> 20, "MiB")
show(memory.plot())
```

### What is the largest queue depth that fits in 256 MiB?

Two. A depth of three makes three distinct decoded images live together. In the notebook you can independently reduce the physical slot count to see the first destructive overwrite.

## 19 · Let the last reader take ownership

Change the two reader times without changing the order between Decode and either reader. Compare the outcome of `p.check` with that of the donation check. Which promise does each call verify?

```python
ports = {
    "preview": ic.Relation("{Preview[]->Decode[]}"),
    "tint": ic.Relation("{Tint[]->Decode[]}")
}
candidate = ic.StorageAnalysis(ports).donation("tint")
clock = ic.Relation(
    "{Decode[]->[0]; Preview[]->[1]; Tint[]->[2]}"
)
p = ic.Problem(clock.domain(), ports["preview"].T | ports["tint"].T)
p.check(clock)
print(candidate.check(ic.Times(clock)).status)
show(candidate.required_orders().plot())
```

### What if we exchange Preview and Tint?

Both still follow Decode. The original dataflow passes, but the proposed reuse fails. Moving Preview earlier or keeping separate storage would protect the old image.

## 36 · Audit a ring buffer

Map the same writes to two physical cells and then to one. The order of computation stays fixed. Use the first failed pair to identify which version disappears before its reader can use it.

```python
k = 2
writes = ic.Set("{ W[i]:0<=i<4 }")
reads = ic.Relation("{ R[i]->W[i]:0<=i<4 }")
cells = ic.Relation(f"{{ W[i]->M[i%{k}]:0<=i<4 }}")
clock = ic.Relation(
    "{ W[i]->[3i]; R[i]->[3i+4] }"
).restrict(writes | reads.domain())
ic.Problem(clock.domain(), reads.T).check(clock)
proof = ic.Times(clock).check_reuse(ic.Reuse(writes, cells, reads))
print(proof.status)
if proof.witness is not None:
    print(proof.witness.before, proof.witness.after)
show(cells.plot())
```

### Which event destroys version zero with one cell?

W[1] writes at time 3. R[0] still needs version zero at time 4. With two cells the overwrite moves to W[2] at time 6.

## 20 · Pick a priority before a weight

Make the preview the first priority and give the reveal a weight of 100 in a later tier. Then put both objectives in one tier. Compare the observed distances to find out when the weight matters.

```python
p = ic.Problem.parse("""
domain={D[i]:0<=i<4; Banner[0]}
chain={D[i]->D[i+1]}
preview={D[0]~Banner[0]}
reveal={D[3]~Banner[0]}
""")
goals = ic.Goals().tier({"preview": 1}).tier({"reveal": 100})
s = p.solve(ic.Solver.shared(goals=goals))
p.check(s)
for name, obs in s.instantiate().observations.items():
    print(name, obs.gap)
show(s.plot())
```

### How can the weight of one hundred change the winner?

Place both goals in the same tier. With this fixed distance the weighted sum then favours the reveal. Reversing the tier order also favours the reveal but expresses a different policy.

## 21 · Trace a Pareto frontier

For eight photos, compare widths four and five before drawing the frontier. Both finish in four ticks. How many MiB could we save by discarding the wider choice? Then rule out every width above a fixed capacity.

```python
n = 8
costs = []
for w in range(1, n+1):
    batches = ic.Set(
        f"[N]->{{ B[b]:b>=0 and {w}*b<N }}"
    ).cardinality()
    costs.append((2*batches(N=n), 128*w))
print("Ticks and MiB", costs)
show(ic.tradeoffs(costs, x_label="ticks", y_label="MiB"))
```

### Which width wins under a 512 MiB cap?

Width four finishes in four ticks. All narrower choices take at least six. Width five would waste 128 MiB without saving a tick. A faster choice needs a larger budget under these assumptions.

## 33 · Search under a hard memory cap

Start with a capacity of 64 bytes. One vector alone needs 16N bytes, so the largest input consumes the entire pool. Reduce the limit by one byte and explain the outcome without enumerating schedules.

```python
from models import fit
capacity = 64
reserved, clock = fit(capacity)
print("Reservation considered", reserved, "bytes")
if clock is None:
    print("No clock in the search fits")
else:
    print("Checked for N from 1 through 4")
    show(clock.plot({"N": 4}))
```

### Does the result extend to N = 5?

The memory claim stops at four. The next vector already needs 80 bytes. A schedule can remain legal at the larger size while exceeding the available memory.

## 34 · Improve a schedule one edit at a time

Try zero, one and three proposals on the same seed. Compare the initial and best peaks with the pool capacity. Why is it important to inspect the winner even when the report gives a best measurement?

```python
import json
from models import fusion
spec = fusion(attempts=3)
report = json.loads(ic.rank(json.dumps(spec)))
print("Initial peak", report["initial"]["scores"])
print("Best peak", report["best"]["scores"])
print("Winner", report["winner"])
for t in report["trials"]:
    print(t["change"]["kind"], t["verdict"]["kind"])
```

### What happens with zero proposals?

Only the seed is measured. It has a score but does not fit. Allowing one proposal can reach a peak of 16 bytes. Here we can prove optimality from the size of one live value. A local search stopping by itself provides no such proof.
