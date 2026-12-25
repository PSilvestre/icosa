Follow one value through a loop. The counters tell us which instructions run. The reads tell us which changes of order preserve the result.

## 01 · Draw a loop nest

Replace the loop over columns with a width supplied at runtime. Start with four columns and draw the points you expect to gain before setting `width` to five. Which inequality would you change to include the endpoint?

```python
width = 4
pixels = ic.Set(
    f"{{ A[i,j] : 0<=i<3 and 0<=j<{width} }}"
)
print(pixels.count(), "visits")
show(pixels.plot())
```

### What changes when the width becomes five?

Each row gains its own instance at column 4. We gain three visits. Reversing the row loop would leave the same set of points. To express that change we will later give each point a time.

## 37 · Find a counterexample to reversal

Run the in-place copy on a row with one bright pixel. Move that pixel and predict where the two traversals disagree.

```python
row = [0, 7, 0, 0]
for step in (1, -1):
    out = row.copy()
    for i in [1,2,3][::step]:
        out[i] = out[i-1]
    print(step, out)
```

### Can the two scans agree on a nonconstant input?

Yes. In [3,3,3,7] the last value is overwritten before it can affect another position. Both scans return four threes.
