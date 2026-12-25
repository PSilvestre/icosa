Bring the pieces together. For each program, predict a result, build a model, check the transformed execution and compare it with a direct calculation.

## 61 · Count work in a wave

Find the intervals ready at tick 2. Change the tick and the row length independently.

```python
work = ic.Set("[N,t] -> { S[i,j] : 0<=i<=j<N and j-i=t }")
params = {"N": 6, "t": 2}
print(work.points(params))
```

### Why does the parallelism shrink by one per tick?

At tick t the left endpoint can be any integer from 0 through N−1−t. That gives N−t independent cells for 0 ≤ t < N. Beyond the last tick the set is empty.

## 62 · Find the final reader

Inspect a producer-to-consumer relation and its inverse. Change the stencil to use three adjacent samples and adjust its bound.

```python
uses = ic.Relation("{M[i]->U[i]:0<=i<5; M[i+1]->U[i]:0<=i<5}")
print("Readers of square 2", uses.restrict(ic.Set("{M[2]}")))
print("Inputs to sum 2", uses.T.restrict(ic.Set("{U[2]}")))
```

### How many slots does the three-sample stream require?

Three. Output 0 needs squares 0, 1 and 2 simultaneously. After that sum, square 0 has no future use, so square 3 can overwrite its slot. The same argument applies at every step.

## 63 · Give the filter a left neighbour

Compute only interior outputs, each using its left, centre and right inputs. Predict both transfer directions before running it.

```python
owner = ic.Relation("{X[i]->D[0]:0<=i<4; X[i]->D[1]:4<=i<8}")
place = ic.Relation("{Y[i]->X[i]:1<=i<7}").then(owner)
reads = ic.Relation("{Y[i]->X[j]:1<=i<7 and i-1<=j<=i+1}")
print(place.T.then(reads) - owner.T)
```

### Why do both devices now receive a value?

Output 3 still needs X[4] on device 0. Output 4 also needs X[3] on device 1. If the two values change each pass, both copies must be refreshed before the boundary outputs run.
