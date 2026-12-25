Which value reaches each read? A conditional store, an erased value and two unordered writers each call for a different answer.

## 06 · Locate the last writer

Fix three writes at times 0, 2 and 4. Move one read across the gaps by setting `time` to 1, 3 and 5. Predict the source of each read. What extra information would you need to put it at time 4?

```python
time = 3
work = ic.Set("{ W[i]:0<=i<3; R[] }")
clock = ic.Relation(
    f"{{ W[i]->[2i]:0<=i<3; R[]->[{time}] }}"
)
a = ic.Accesses(
    reads=ic.Relation("{ R[]->X[0] }"),
    must_writes=ic.Relation("{ W[i]->X[0]:0<=i<3 }")
)
flow = a.analyze(work, ic.Times(clock)).raw
print(flow.pairs())
show(flow.plot())
```

### Which change makes W[2] supply the read?

Move the read to time 5. All three writes precede it and the last one wins. Placing the read at time 4 would require an additional rule to settle the tie.

## 07 · Preserve a snapshot

Name the two writes First and Last. Initially they share X[0]. Move Last to X[1] and predict which of the three relations will become empty. Check the names at both ends of each surviving pair.

```python
slot = 0
clock = ic.Relation(
    "{ First[]->[0]; Read[]->[1]; Last[]->[2] }"
)
writes = ic.Relation(
    f"{{ First[]->X[0]; Last[]->X[{slot}] }}"
)
a = ic.Accesses(must_writes=writes,
    reads=ic.Relation("{ Read[]->X[0] }"),
    exit=writes.range())
facts = a.analyze(clock.domain(), ic.Times(clock))
for kind in ("raw", "war", "waw"):
    print(kind, getattr(facts, kind).pairs())
```

### Which constraint survives moving Last to slot 1?

First must still supply Read. The two other conflicts over X[0] disappear because Last no longer writes there.

## 56 · Remove the unconditional initializer

Let the only store be optional. Ask whether a read could have no source. Then supply a caller value at entry.

```python
t = ic.Relation("{B[]->[0];C[]->[1]}")
a = ic.Accesses(may_writes=ic.Relation("{B[]->X[0]}"),
                reads=ic.Relation("{C[]->X[0]}"))
f = a.analyze(t.domain(),ic.Times(t))
print("Possible input", f.live_in.pairs())
print("Possible missing source", f.may_no_source.pairs())
```

### Does a possible source imply initialization on every path?

No. When B skips the store, C needs the caller’s value. Declaring an entry value makes that requirement explicit. It does not turn B into a definite writer.

## 57 · Move the kill past a read

Compare two original orders for the same access relations. Inspect which read becomes invalid.

```python
a = ic.Accesses(must_writes=ic.Relation("{W[]->X[0]}"),
    reads=ic.Relation("{R[]->X[0]}"),kills=ic.Relation("{K[]->X[0]}"))
for k in (1,3):
    t = ic.Relation(f"{{W[]->[0];R[]->[2];K[]->[{k}]}}")
    f = a.analyze(t.domain(),ic.Times(t))
    print(k, f.killed.pairs(), f.raw.pairs())
```

### Why is a kill after R harmless for this read?

The definition survives until R has consumed it. Another read after K would still need a new definition.

## 58 · Find the final writer per cell

Write four cells, then overwrite only the even ones. Predict which original writes remain visible.

```python
t = ic.Relation("{A[i]->[0,i]:0<=i<4; B[i]->[1,i]:i=0 or i=2}")
a = ic.Accesses(must_writes=ic.Relation("{A[i]->X[i]:0<=i<4; B[i]->X[i]:i=0 or i=2}"),
    exit=ic.Set("{X[i]:0<=i<4}"))
f = a.analyze(t.domain(),ic.Times(t))
print(f.live_out.pairs())
show(f.live_out.plot())
```

### Which A instances survive?

A[1] and A[3] supply the odd cells. A later write to a different cell cannot kill either definition.

## 59 · Compare the two serializations

Keep the same two stores and read. Exchange the write timestamps while keeping the read last.

```python
a = ic.Accesses(reads=ic.Relation("{R[]->X[0]}"),
    must_writes=ic.Relation("{A[]->X[0];B[]->X[0]}"))
for k in (0,1):
    t = ic.Relation(f"{{A[]->[{k}];B[]->[{1-k}];R[]->[2]}}")
    print(k, a.analyze(t.domain(),ic.Times(t)).raw.pairs())
```

### What would two distinct destinations change?

Only a store to the reader’s own location can supply it. Independent writes to distinct cells remove this particular ambiguity.

## 71 · Leave a hole between writers

Subtract a union of singleton stores from a full row. Then include the missing index. Predict which reads still require an input.

```python
row = ic.Set("{X[i]:0<=i<7}")
written = ic.Set("{X[0];X[1];X[2];X[4];X[5];X[6]}")
missing = row-written
print("Missing", missing.points())
print("After repair", (row-(written|ic.Set("{X[3]}"))).count())
show(written.plot())
```

### Why would replacing the stores by their convex hull be wrong?

The hull fills the hole at X[3]. It would falsely claim the caller need not supply that input. Consecutive runs may be combined on either side while preserving the gap.
