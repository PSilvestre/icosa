Turn a graph of pairs into a function. Derive a formula on each region and ask when counting its points produces a more complicated function.

## 49 · Locate a group by inversion

Reverse the graph and ask which pixels share a header. Include negative indices.

```python
g = ic.Relation("{X[i]->B[floor(i/3)]:-6<=i<=6}")
print(g.T.image(ic.Set("{B[-1]}")).points())
show(g.plot())
```

### Is the inverse a function?

No. Bin −1 alone maps to −3, −2 and −1. The original graph is single-valued but loses the lane.

## 50 · Leave a hole in the graph

Remove one point of the middle piece and test both uniqueness and coverage.

```python
p = ic.Set("{P[i]:-1<=i<=4}")
g = ic.Relation("{P[-1]->X[0]; P[i]->X[i]:0<=i<3; P[4]->X[3]}")
print(g.is_single_valued(), (p-g.domain()).points())
show(g.plot())
```

### Can the result be evaluated at every input?

No. P[3] has no answer. Single-valuedness means at most one answer and permits an empty fiber.

## 51 · Reassemble a pair of coordinates

Store the bank and the lane. Recover the address by applying an affine function to the pair.

```python
parts = ic.Relation("{A[x]->T[floor(x/2),x%2]:0<=x<6}")
join = ic.Relation("{T[b,l]->A[2b+l]}")
print(parts.then(join) == parts.domain().identity())
show(parts.plot())
```

### If we drop the lane, can we recover every address?

No. Addresses 0 and 1 map to the same bank. Keeping the two outputs together makes the transformation invertible on its image.

## 04 · Count a triangle symbolically

Check the formula at a size too large to draw. Then change one inequality so that each photo is compared only with earlier photos. Predict the new count before you run the program.

```python
pairs = ic.Set("[N] -> { A[i,j] : 0<=j<=i<N }")
count = pairs.cardinality()
for n in (1, 4, 6, 1000000):
    print(n, count(N=n))
show(pairs.plot({"N": 6}))
```

### What does excluding self-comparisons save?

The diagonal contains exactly N points. Replace `j<=i` with `j<i`. Subtracting N gives N(N − 1)/2 for nonnegative N. At N = 1 the strict triangle is empty.

## 52 · Shift the residue

Process the odd positions instead. Derive the new cost before running the example.

```python
d = ic.Set("[N]->{A[i]:0<=i<N and i%2=1}")
total = d.weighted(ic.Relation("{A[i]->[i+1]}"))
for n in range(7):
    print(n, total(N=n))
```

### What polynomial gives the cost of c visits now?

The charges are 2, 4, …, 2c. Pairing opposite ends gives c(c+1). Here c is the floor of N/2 for nonnegative N.

## 69 · Turn a count into a cost

Count one operation per pair of positions including a final singleton. Convert the count to a guarded expression, then square it to price all pairs of operations.

```python
work = ic.Set("[N]->{P[i]:0<=2i<N}")
count = ic.QuasiPolynomial.from_count(work.cardinality())
pairs = count**2
for n in (-1,0,3,4,5):
    print(n, count.evaluate([], {"N":n}), pairs.evaluate([], {"N":n}))
```

### Why does the answer for N = −1 differ from an undefined charge?

There are no visits at that binding. The count is defined and equals zero, so its square is also zero. Conversion preserves the total count function.

## 70 · Combine two short price lists

Let one plan cover sizes 1 to 3 and another sizes 3 to 5. Evaluate the cheapest and most expensive available plans, including size 6.

```python
Q = ic.QuasiPolynomial
a = Q.constant(ic.Set("{S[i]:1<=i<=3}"),7)
b = Q.constant(ic.Set("{S[i]:3<=i<=5}"),4)
cheap = ic.QuasiFold.min([a]).combine(ic.QuasiFold.min([b]))
dear = ic.QuasiFold.max([a,b])
for i in (2,3,4,6):
    print(i, cheap.evaluate([i]), dear.evaluate([i]))
```

### Why is the last answer missing for both folds?

Neither plan is available at six. Taking a maximum cannot manufacture a value any more than taking a minimum can.
