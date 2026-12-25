Lower a checked order to loops, distribute the work, and account for communication and repeated computation at tile boundaries.

## 23 · Generate a Rust loop

Specialize the same suffix sum for N = 4 and N = 1. Read the scan description first. In the generated Rust, find the callback argument that turns an increasing counter into a decreasing array index.

```python
p = ic.Problem.parse("""
domain=[N]->{Sum[i]:0<=i<N}
next=[N]->{Sum[i+1]->Sum[i]}
""")
s = p.solve()
p.check(s)
size = {"N": 4}
print(s.loops(known=size))
print(s.rust(known=size))
```

### Which calls remain at N = 1?

Only Sum[0] remains. There is no edge to a next output. The notebook replays the checked order on a list of inputs. The course tests compile the emitted Rust and compare its trace with that order.

## 76 · Specialize a loop before reading its instructions

Compare a symbolic scan with the same schedule specialized to an empty input. Then set N to 5 and inspect the call index.

```python
clock = ic.Relation("[N]->{P[i]->[i]:0<=i<N}")
p = ic.Problem(clock.domain(),[])
s = ic.Schedule.from_map(p,clock)
p.check(s)
for size in (None,0,5):
    known = {} if size is None else {"N":size}
    print(size, [node.kind for node in s.loop_tree(known=known)])
    print(s.loops(known=known))
```

### Why can specialization remove all calls without changing the schedule?

The original clock describes a family of domains. At N = 0 the domain has no instances. The generated program for that binding has no work to perform.

## 24 · Derive a triangular C scan

Try keeping only the even columns of each row. Compare the resulting list of positions with the prefix that the loop would emit from the row count alone. What check should stop code generation?

```python
n = 4
triangle = ic.Set(
    f"{{ Cell[i,j]:0<=j<=i<{n} }}"
)
points = [ij for _, ij in triangle.points()]
for i in range(n):
    columns = sorted(j for r, j in points if r == i)
    stop = len(columns)
    assert columns == list(range(stop))
    print(f"for (int j=0; j<{stop}; ++j) visit({i}, j);")
show(triangle.plot())
```

### Can we use the same emitter for even columns only?

No. In row 2 the valid columns would be 0 and 2. A stop of two visits 0 and 1. A stride or a guard must express the missing indices.

## 25 · Map CUDA lanes to elements

Keep the problem size fixed at ten, but change the block width. Check coverage and injectivity separately. Then count idle lanes for widths four and five. Predict what a missing upper-bound guard would do.

```python
w = 4
blocks = (10+w-1)//w
lanes = ic.Set(
    f"{{ Lane[b,t]:0<=b<{blocks} and 0<=t<{w} }}"
)
stores = ic.Relation(
    f"{{ Lane[b,t]->X[{w}b+t]:{w}b+t<10 }}"
).restrict(lanes)
assert stores.range() == ic.Set("{X[i]:0<=i<10}")
assert stores.is_injective()
print("Idle lanes", (lanes-stores.domain()).points())
show(stores.plot())
```

### How many lanes are idle with width five?

Two complete blocks cover ten elements. None are idle. That arithmetic alone cannot predict whether width five runs faster on a real device.

## 26 · Pad a row to avoid bank conflicts

Compare all three layouts, then add pitch seven. Predict which banks will serve the four reads before running the code.

```python
column = ic.Set("{ Cell[i,0]:0<=i<4 }")
bank = ic.Relation("{ Word[w]->Bank[w%4] }")
print("pitch  banks in row order  rounds")
for pitch in (4, 5, 6):
    word = ic.Relation(f"{{ Cell[i,j]->Word[{pitch}i+j] }}")
    where = word.then(bank).restrict(column)
    banks = [b for _, (_, [b]) in sorted(where.pairs())]
    rounds = max(banks.count(b) for b in banks)
    print(f"{pitch:>5}  {str(banks):<18}  {rounds}")
```

### How can pitch seven match pitch five?

Words 0, 7, 14 and 21 use banks 0, 3, 2 and 1. The bank order reverses, yet each bank still serves just one word. Pitch five gets the same service time with two fewer padding words per row.

## 27 · Find the halo of a shard

Follow each device to its outputs and from there to the input words. Subtract the words it already owns. Give device zero a local copy of X[4] and check which transfer still has to cross the boundary.

```python
compute = ic.Relation("{Y[i]->D[floor(i/4)]:0<=i<8}")
owner = ic.Relation("{X[i]->D[floor(i/4)]:0<=i<8}")
reads = ic.Relation(
    "{Y[i]->X[j]:0<=i<8 and 0<=j<8 and i-1<=j<=i+1}"
)
missing = compute.T.then(reads) - owner.T
print(missing.pairs())
show(missing.plot())
```

### What would one valid replica of X[4] on device zero save?

It removes the fetch by device zero. Device one still needs X[3]. Both transfers disappear if the other replica is valid as well.

## 28 · Overlap work across devices

Decode, send and resize four photos. Each resource handles one photo per step. Compare the event graph with a version in which every resize must finish before the next decode starts.

```python
p = ic.Problem.parse("""
domain={D[i]:0<=i<4; S[i]:0<=i<4; R[i]:0<=i<4}
send={D[i]->S[i]}
receive={S[i]->R[i]}
serial={D[i]->D[i+1]; S[i]->S[i+1]; R[i]->R[i+1]}
""")
plan = p.wavefronts()
print([len(tick) for tick in plan.steps])
print("Steps", len(plan.steps))
show(plan.plot())
```

### Which new rule would serialize the entire pipeline?

Require R[i] before D[i+1]. The next photo can no longer begin before the previous resize finishes. That restores twelve steps under the unit-duration assumption.

## 29 · Measure a tile’s input footprint

Try a width that does not divide eight. A **fiber** fixes one source and retains its possible targets. Count the input words in each tile’s fiber, including the shared bias once. Which tile determines the minimum uniform capacity?

```python
w = 3
groups = ic.Relation(
    f"{{Y[i]->Tile[floor(i/{w})]:0<=i<8}}"
)
reads = ic.Relation("{Y[i]->X[i]; Y[i]->X[i+1]; Y[i]->Bias[]}")
footprint = groups.T.then(reads)
size = footprint.fibers(["tile"]).cardinality()
print("Maximum words", size.maximum())
show(footprint.plot())
```

### Why is the last tile smaller at width three?

Only outputs 6 and 7 remain. They use X[6], X[7], X[8] and the bias, for four words instead of five.

## 30 · Price recomputation at a boundary

Count distinct intermediate values, then count pairs of tiles and values. The difference is the extra work of independent tiles. Plot it against the peak number of slots. Keep only the choices that fit five slots.

```python
costs = []
reads = ic.Relation("{Y[i]->Mid[i]; Y[i]->Mid[i+1]}")
for w in range(1, 9):
    groups = ic.Relation(
        f"{{Y[i]->Tile[floor(i/{w})]:0<=i<8}}"
    )
    need = groups.T.then(reads)
    extra = need.wrap().count() - need.range().count()
    peak = need.fibers(["tile"]).cardinality().maximum()
    costs.append((extra, peak))
print("Extra work, peak slots", costs)
show(ic.tradeoffs(costs, x_label="extra work", y_label="slots"))
```

### Which width minimizes extra work with five available slots?

Width four needs five slots and creates two tiles. Its single boundary costs one repeated evaluation. Any smaller width makes at least three tiles. Width eight avoids all repeats but would require nine slots.
