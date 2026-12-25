How can a finite formula describe every size of a loop? Build the language from integer addition, then learn to hide variables, find witnesses and recognize its limits.

## 42 · Split a variable stride into cases

Restrict the stride to two known values. Bind a third value and inspect what the formula claims.

```python
family = ic.Set("[S]->{A[i,j]:0<=i<4 and ((S=2 and j=2i) or (S=3 and j=3i))}")
for s in (2,3,4):
    print(s, family.bind(S=s).points())
show(family.plot({"S":3}))
```

### Does the empty result for S = 4 prove the original loop empty?

Only the two specified cases are modelled. A caller must guarantee the restriction or provide a fallback.

## 43 · Project a many-to-one map

Map six iterations into pairs of lanes. Project out the iteration number, then compare the counts.

```python
pairs = ic.Set("{P[bin,i]:0<=i<6 and 2bin<=i<2bin+2}")
bins = pairs.project(1)
print(pairs.count(), bins.count())
show(pairs.plot())
```

### Why does the projected count halve?

Each bin has two witnesses. Existential projection records whether at least one exists, so it counts each bin once.

## 44 · Prove a property of an empty window

Choose only offsets strictly between zero and one. Compare centres with some enabled offset to centres with no bad offset.

```python
centres = ic.Set("{A[i]:0<=i<7}")
reads = ic.Set("{A[i,d]:0<=i<7 and 0<d<1}")
bad = reads - ic.Set("{A[i,d]:0<=i+d<7}")
print(reads.project(1).count(),(centres-bad.project(1)).count())
```

### Why do the answers differ by seven?

No integer lies strictly between zero and one. Every centre has zero reads and therefore zero invalid reads.

## 45 · Recover an input from its lane

Reverse a four-lane layout and ask which pixel occupies a chosen slot.

```python
layout = ic.Relation("{X[i]->T[floor(i/4),i%4]:-8<=i<8}")
print(layout.T.image(ic.Set("{T[-1,3]}")).points())
show(layout.plot())
```

### Is T[0,4] a legal alias for T[1,0]?

No. The lane must be below four. The arithmetic expression 4q + r alone would admit both descriptions.

## 65 · Find an absent space

Compare a named empty space with a single zero-dimensional visit and a parameter-only condition.

```python
s = ic.Set("[N]->{ A[i]:false; B[]; : N>0 }")
for signature, params, pieces in s.basic_pieces():
    print(signature, params, len(pieces))
```

### Why keep A in the description if it contributes no visits?

Its name and arity still identify the coordinates expected by clients. A group with no pieces cannot accept a visit. B[] instead names one visit with no varying coordinate.

## 68 · Find the hole in a progression

Compare an empty coordinate, a fixed one and three values with uneven spacing.

```python
for s in ("{A[i]:false}", "{A[-3]}", "{A[1];A[5];A[13]}"):
    print(s, ic.Set(s).stride(0)[0][1])
```

### Why does the last answer permit 9?

The differences 4 and 12 have greatest common divisor 4. The tightest progression containing all three points has residue 1 modulo 4. It passes through 9 even though the set skips it.

## 46 · Transpose the scan

Express each pixel as [column,row] and use a single source. Compare with the row-major result.

```python
order = ic.Relation("{Image[]->Time[j,i]:0<=i<=4 and 0<=j<=4-i}")
print(order.lex_max().pairs())
show(order.range().plot())
```

### Which original pixel is last?

The maximum time [4,0] encodes column 4 and row 0. The original pixel is P[0,4].

## 47 · Find a counterexample to a simplification

Drop both endpoints of a guard. Search both set differences and ask Icosa for a violating point.

```python
scope = ic.Set("{X[i]:-2<=i<=6}")
a = ic.Set("{X[i]:0<=i<=4}")
b = ic.Set("{X[i]:1<=i<=5}")
bad = ((a-b)|(b-a)) & scope
print(bad.count(),bad.sample())
show(bad.plot())
```

### What does the sample establish?

Either endpoint 0 or 5 disproves equivalence. A single sample need not describe every disagreement.

## 48 · Compare the hull with a bounding box

Take three corners of a square. Compute the integer hull and compare it with the whole square.

```python
p = ic.Set("{P[0,0];P[0,3];P[3,0]}")
box = ic.Set("{P[i,j]:0<=i<=3 and 0<=j<=3}")
h = p.integer_hull()
print(p.count(),h.count(),box.count())
show(h.plot())
```

### Why does the hull omit (3,3)?

All three corners satisfy i + j ≤ 3. Convex combinations preserve this inequality. The box discards the coupling between the coordinates.

## 66 · Extrapolate an address rule

Compute the affine hull of a relation. Ask what the model predicts for a source outside its original domain.

```python
r = ic.Relation("[N]->{A[i]->X[2i+N]:0<=i<=3}")
h = r.affine_hull()
print(h == ic.Relation("[N]->{A[i]->X[2i+N]}"))
print(h.bind(N=1).image(ic.Set("{A[4]}")).points())
```

### Does the predicted address prove a read at A[4]?

No. The equality gives X[9] at that input, but the original relation stops at A[3]. Intersect with the true source domain before using the prediction.

## 67 · Distinguish a missing vertex from a fractional one

Evaluate the same parametric corner at a negative, odd and even allocation size.

```python
s = ic.Set("[N]->{A[x]:2x=N and N>=0}")
v, = s.vertices()
for n in (-1,3,4):
    print(n, v.evaluate(N=n), s.bind(N=n).count())
```

### Which two sizes give zero integer points for different reasons?

At −1 the parameter guard fails. At 3 the rational corner exists at 3/2 but is off the integer lattice.
