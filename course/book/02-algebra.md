Describe a collection of visits, then put arrows between collections. We will use the same operations for pixels, addresses and devices.

## 38 · Find the missing pixel

Compute the complement of two crops inside a row of length six. Change the name of the second crop from X to Y.

```python
row = ic.Set("{X[i]:0<=i<6}")
a = ic.Set("{X[i]:0<=i<3}")
b = ic.Set("{X[i]:4<=i<6}")
gap = row - (a | b)
print(gap.points())
show(gap.plot())
```

### Why does renaming the second crop enlarge the gap?

No Y point can cover an X point. The gap grows from X[3] alone to X[3], X[4] and X[5].

## 02 · Sample a damaged image

Predict the number of visits before and after removing A[1,4] for strides two, three and four. Two of these strides produce the same number of candidate visits. Will they still agree after the subtraction?

```python
step = 2
samples = ic.Set(
    f"{{ A[i,j] : 0<=i<3 and 0<=j<9 and j%{step}=0 }}"
)
clean = samples - ic.Set("{ A[1,4] }")
print(samples.count(), "before", clean.count(), "after")
show(clean.plot())
```

### Will a stride of four skip the damaged pixel?

It reaches columns 0, 4 and 8. Nine candidate visits become eight. Stride three also gives nine candidates, but all nine survive.

## 03 · Follow a blur in both directions

Begin with an edit to X[2]. First find the outputs that need updating. Then collect all the inputs needed to update just those outputs. Repeat with X[0] and explain the difference using the bounds on i.

```python
reads = ic.Relation(
    "{ A[i] -> X[j] : 0<=i<5 and i<=j<=i+1 }"
)
changed = ic.Set("{ X[2] }")
redo = reads.preimage(changed)
print("Recompute", redo.points())
print("Fetch", reads.image(redo).points())
show(reads.plot())
```

### How many averages depend on the first input?

Only A[0] can reach X[0]. The second algebraic possibility, A[−1], falls outside the domain. This is why the bounds travel with the relation.

## 39 · Delete a route

Restrict the source of a bijection. Test coverage using the original input and output sets.

```python
r = ic.Relation("{I[i]->B[3-i]:0<=i<4}")
short = r.restrict(ic.Set("{I[i]:i<3}"))
print(short.is_injective(), short.is_single_valued())
print((r.range()-short.range()).points())
show(short.plot())
```

### Can a source restriction destroy injectivity?

Deleting pairs cannot create a collision. Here it removes the only arrow to B[0], so coverage is lost.

## 40 · Filter before composing

Delete pixel X[1] before the two paths merge. Compare the remaining device requirements with the original.

```python
r = ic.Relation("{Y[0]->X[0];Y[0]->X[1]}")
s = ic.Relation("{X[0]->D[0];X[1]->D[0]}")
one = r.restrict(target=ic.Set("{X[0]}"))
print(one.then(s) == r.then(s))
show(one.then(s).plot())
```

### Does the same device set prove the blur still has both inputs?

No. Device 0 remains reachable through X[0]. The missing X[1] matters to the computation even though the device list is unchanged.

## 41 · Take a slice of a wrapped relation

Pin the source coordinate to 1, then recover the arrows. Compare this with restricting the original relation.

```python
r = ic.Relation("{A[i]->B[j]:0<=i<=j<4}")
part = r.wrap().fix(0,1).unwrap()
print(part == r.restrict(ic.Set("{A[1]}")))
show(part.plot())
```

### Which pairs remain?

A[1] can reach B[1], B[2] and B[3]. Fixing a coordinate preserves it. Projecting it away would forget it.

## 64 · Trade certainty for a smaller search

Ask for all path lengths with a zero frontier budget. Compare its four-step slice with the direct computation. Then try the default budget of 64.

```python
r = ic.Relation("{A[]->B[]; B[]->A[]}")
paths = r.powers(budget=0)
four = paths.relation.image(ic.Set("{[4]}")).unwrap()
print("Exact family", paths.exact)
print("Extra pairs at length four", (four-r.power(4)).pairs())
assert r.power(4) <= four
show(r.power(4).plot())
```

### Does equality at one length prove the whole family exact?

No. It establishes that particular slice. Other lengths may still admit false positives. Check the family’s exactness flag before relying on arbitrary positive answers.
