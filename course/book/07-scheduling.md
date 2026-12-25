Construct a legal order one coordinate at a time. Then ask which operations can run together and how changing the order affects storage.

## 08 · Move one timestamp

Deliberately put two operations at the same time. Inspect the missing pair, then try moving the middle update one tick in each direction. A full schedule check also verifies that each operation has a well-defined time.

```python
t = 4
work = ic.Set("{ A[i]:0<=i<4 }")
edges = ic.Relation("{ A[i]->A[i+1] }").restrict(work, work)
clock = ic.Relation(
    f"{{ A[0]->[0]; A[1]->[2]; A[2]->[{t}]; A[3]->[6] }}"
)
missing = edges - clock.lex_less_than(clock)
print("Missing", missing.pairs())
if missing.is_empty():
    ic.Problem(work, edges).check(clock)
show(clock.plot())
```

### What happens at t = 2?

A[1] and A[2] tie. A tie cannot satisfy a strict order on its own. A later time coordinate could break it, but a negative first difference would already have reversed the edge.

## 09 · Skew a diagonal dependence

Try three choices of `axes` on the same square grid. Compare `i+j,i`, `j,i` and `i,-j`. Compute the change in each coordinate along one edge before asking Icosa to check them all.

```python
grid = ic.Set("{ A[i,j]:0<=i<3 and 0<=j<3 }")
edge = ic.Relation("{ A[i,j]->A[i+1,j-1] }").restrict(grid, grid)
axes = "i+j,i"
clock = ic.Relation(f"{{ A[i,j]->[{axes}] }}").restrict(grid)
bad = edge - clock.lex_less_than(clock)
print("Reversals or ties", len(bad.pairs()))
if bad.is_empty():
    ic.Problem(grid, edge).check(clock)
show(clock.plot())
```

### What if the new axes are j,i?

All four edges go backwards. Try i,−j instead. The row still increases and the column reversal is harmless.

## 10 · Discover a cycle between tiles

Here we use tiles of side two. Follow a tile back to its members with `tile.T`, cross one dependence and find the destination tile. Remove self-edges before testing the result. Change `col` from `j` to `i+j` and repeat.

```python
d = ic.Set("{ A[i,j]:0<=i<4 and 0<=j<4 }")
col = "j"
tile = ic.Relation(
    f"{{ A[i,j]->T[floor(i/2),floor(({col})/2)] }}"
).restrict(d)
deps = ic.Relation(
    "{ A[i,j]->A[i+1,j-1]; A[i,j]->A[i+1,j+1] }"
)
blocks = tile.range()
cross = tile.T.then(deps).then(tile) - blocks.identity()
cycle = ic.Problem(blocks, cross).diagnose_cycle()
print("Cycle between blocks", cycle is not None)
show(cycle.plot() if cycle is not None else tile.plot())
```

### Why does changing col to i+j break the cycle?

The two possible changes in i+j are zero and two. Both block indices can only stay fixed or increase. Crossing an actual boundary increases at least one of them.

## 11 · Fuse a photo pipeline

Compare the two placements of the phase coordinate and record the peak memory. Now add a rule requiring the next decode before each resize where that neighbour exists. Find the first pair that prevents fusion.

```python
p = ic.Problem.parse("""
domain={D[i]:0<=i<4; R[i]:0<=i<4}
read={D[i]->R[i]}
""")
for axes in ("0,i", "i,0"):
    other = axes.replace("0", "1")
    clock = ic.Relation(
        f"{{ D[i]->[{axes}]:0<=i<4; R[i]->[{other}]:0<=i<4 }}"
    )
    s = ic.Schedule.from_map(p, clock)
    p.check(s)
    mem = s.instantiate().memory({"D": (128 << 20, ["read"])})
    print(axes, mem.peak_bytes >> 20, "MiB")
    show(mem.plot())
```

### Can we always run the loops in fused order?

No. A resize that needs the next photo would sometimes run before that photo was decoded. Add the missing rule and recheck the proposed map.

## 12 · Read a schedule tree

Keep the printed times fixed while changing `unordered` from True to False. Inspect the predecessors of R[1] in the playground. Which pairs become guaranteed even though the printed times have stayed the same?

```python
unordered = True
photos = [ic.Set(f"{{ D[{i}]; R[{i}] }}") for i in range(2)]
domain = photos[0] | photos[1]
p = ic.Problem(domain, ic.Relation("{ D[i]->R[i] }"))
clock = ic.Relation("{ D[i]->[i,0]; R[i]->[i,1] }").restrict(domain)
root = ic.Schedule.from_map(p, clock)
s = root.edit([ic.Edit.split(photos, unordered=unordered)])
p.check_order(s.order())
p.check(s.schedule_map)
print(len(s.order().pairs()), "guaranteed pairs")
show_tree(s)
```

### How many pairs does sequencing the branches add?

Two operations in the first branch can each precede two in the second. That adds four pairs to the two internal ones. The serialized trace can look identical in both cases.

## 13 · Turn infinitely many tests into three weights

Hold `a` fixed at 1 and sweep `b` through −3, −2 and −1. Predict both the failing weight and a corner that witnesses it. Compare the number of negative delays with the number of ties. Finally, enlarge the triangle. Why does `n` appear in both the bound and the delay?

```python
n, a, b = 6, 1, -3
points = ic.Set(f"{{ C[x,y]:0<=y<=x<={n} }}")
delay = f"{n} + {a}*x + {b}*y"
early = points & ic.Set(f"{{ C[x,y]: {delay} < 0 }}")
ties = points & ic.Set(f"{{ C[x,y]: {delay} = 0 }}")
print("Weights", 1, 1+a, 1+a+b)
print("Reversals", early.count(), "Ties", ties.count())
show(points.plot())
if not early.is_empty():
    show(early.plot())
```

### With a = 1, where does the last reversal disappear?

At b = −2 the last weight is zero. The corner (6,6) ties. The same calculation gives a tie at (N,N) for every positive N. At b = −1 every weight is positive. A rational certificate covers fractional points too. On 0 ≤ 2x ≤ 3 the delay 1 − x passes at both integer points but fails at 3/2. Checking the original integer pairs can recover choices a rational test would discard.

## 60 · Reverse the tie breaker

Compare the same two clocks on a vertical chain. Leave the first coordinate constant and negate the second. Then replace the first zero by i in both clocks.

```python
work = ic.Set("{A[i]:0<=i<4}")
edges = ic.Relation("{A[i]->A[i+1]:0<=i<3}")
for stamp in ["[0,i]", "[0,-i]"]:
    clock = ic.Relation(f"{{A[i]->{stamp}}}").restrict(work)
    print(stamp, "misses", len((edges-clock.lex_less_than(clock)).pairs()))
```

### When does the sign of the second coordinate matter?

With zero first, the sign decides all three edges. With i first, every edge already moves forward. The second coordinate can decrease freely.

## 14 · Compare Pluto and Feautrier

Compare the first timestamp coordinate in each column. Find two operations tied in one column and separated in the other. Read their complete timestamps before deciding whether either schedule needs repair.

```python
p = ic.Problem.parse("""
domain={A[i,j]:0<=i<3 and 0<=j<3}
right={A[i,j]->A[i,j+1]}
down={A[i,j]->A[i+1,j]}
""")
compare(p, "pluto", "feautrier")
```

### How can two legal schedules contain different ties?

One can let the first coordinate distinguish rows and a later coordinate distinguish columns. Another can separate both edge directions immediately. A tie between independent cells on a diagonal needs no ordering rule.

## 15 · Advance a parallel wavefront

Remove the line defining `left`. Predict how many cells can start at step zero and how many steps the last cell needs. Check that the total number of executed cells stays the same.

```python
n = 4
p = ic.Problem.parse(f"""
domain={{ A[i,j]:0<=i<{n} and 0<=j<{n} }}
up={{ A[i,j]->A[i+1,j] }}
left={{ A[i,j]->A[i,j+1] }}
""")
plan = p.wavefronts()
print("Active cells", [len(s) for s in plan.steps])
show(plan.plot())
```

### What changes if we remove the left rule?

The columns become independent. Every cell in the top row can start together, and each column still needs n steps. The new critical path has n operations.

## 72 · Change the order of independent children

Turn two independent children into an unordered set. Compare the guaranteed pairs before and after the edit, then reverse the siblings and restore a sequence.

```python
work = ic.Set("{A[0];A[1]}")
p = ic.Problem(work,[])
s = ic.Schedule.from_map(p,ic.Relation("{A[i]->[i]}").restrict(work))
fork = s.edit([ic.Edit.split([ic.Set("{A[0]}"),ic.Set("{A[1]}")])])
free = fork.rewrite([ic.Rewrite.branch([],True)])
back = free.rewrite([ic.Rewrite.reorder([],[1,0]),ic.Rewrite.branch([],False)])
for tree in (fork,free,back):
    p.check(tree)
    print(tree.groups()[0].branch, tree.order().pairs())
show_tree(free)
```

### Why does the middle schedule have no guaranteed pair?

Its children share no required edge. A set permits both orders, even if the schedule map happens to list one child first.

## 73 · Merge the bands again

Split two schedule coordinates, tile the second, then merge the two bands. Inspect both the band boundaries and the time map.

```python
clock = ic.Relation("{A[i,j]->[i,j]:0<=i<2 and 0<=j<4}")
p = ic.Problem(clock.domain(),[])
s = ic.Schedule.from_map(p,clock)
t = s.rewrite([ic.Rewrite.split_band([],0,1),ic.Rewrite.tile_band([],1,[2])])
m = t.rewrite([ic.Rewrite.merge_bands([],0)])
for schedule in (t,m):
    p.check(schedule)
    print([(a,b) for a,b,_,_ in schedule.groups()[0].bands])
print("Same times", t.schedule_map == m.schedule_map)
```

### Did merging undo tiling?

No. One band now spans three coordinates. The tile number remains part of each timestamp.

## 74 · Replicate both endpoints of a rule

Create two copies of a producer and three copies of a consumer. Use the contraction to derive the order inherited by the copies.

```python
back = ic.Relation("{X[i]->A[]:0<=i<2; Y[j]->B[]:0<=j<3}")
before = ic.Relation("{A[]->B[]}")
pairs = back.then(before).then(back.T)
print(pairs.wrap().count(), "required pairs")
show(pairs.plot())
```

### Would pairing equal indices suffice?

No. Each of the two X copies inherits an edge to each of the three Y copies. This derives the six necessary order constraints. Whether the copies themselves may execute still depends on their effects.

## 75 · Follow an inserted store through a later edit

Add a private store, then mark the resulting tree. Inspect the mark and check that the schedule still carries its effects.

```python
work = ic.Set("{A[]}")
base = ic.Schedule.from_map(ic.Problem(work,[]),ic.Relation("{A[]->[0]}"))
bound = base.bind_effects(ic.Accesses().analyze(work,base.times))
clock = ic.Relation("{A[]->[0]; S[]->[1]}")
p = ic.Problem(clock.domain(),ic.Relation("{A[]->S[]}"))
s = ic.Schedule.from_map(p,clock)
a = ic.Accesses(must_writes=ic.Relation("{S[]->T[]}"))
facts = a.analyze(clock.domain(),s.times)
add = ic.Rewrite.extend(s,ic.Relation("{[]->S[]}"),0,facts)
marked = bound.rewrite([add]).edit([ic.Edit.mark("status")])
p.check(marked)
print(marked.has_effects, marked.groups()[0].marks)
show_tree(marked)
```

### Can a viewer recover the tree by saving the schedule as JSON?

Bound effects cannot be serialized that way. Inspect the groups, time map and guaranteed pairs directly. A mark supplies a name for later passes and leaves the checked write in place.

For example, first split one load into two reads and then add a status store. The intermediate domain contains the two reads and every unchanged operation. The final domain also contains the store. Icosa’s Rust ISL adapter checks nested changes with `import_staged`. It needs the intermediate schedule and its effects because a final list of timestamps cannot explain which operations were copied and which were inserted.
