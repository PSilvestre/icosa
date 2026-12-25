Start from the original code. Recover the work, the memory it touches and the order in which effects occur. Record what you must assume about the caller.

## 53 · Change the upper bound

Allow j = i as well. Test the allocation by finding the source of each invalid address.

```python
s = ic.Set("{S[i,j]:1<=i<5 and 0<=j<=i and (i+j)%2=0}")
r = ic.Relation("{S[i,j]->X[i,j+1]}").restrict(s)
bad = r.range() - ic.Set("{X[i,j]:0<=i<5 and 0<=j<5}")
print(r.preimage(bad).points())
show(r.plot())
```

### Which newly admitted visit breaks the bound?

S[4,4] passes the parity test and asks for X[4,5]. The inclusive bound removed the one-column margin.

## 05 · Prove that a shift stays in bounds

Change the sign of the shift. Follow the bad **addresses** back to the **visits** that requested them. Why might testing this example with ordinary Python list indices hide the error?

```python
d = 1
read = ic.Relation(
    f"{{ A[i] -> X[i+({d})] : 0<=i<6 }}"
)
allocated = ic.Set("{ X[i] : 0<=i<6 }")
outside = read.range() - allocated
print("Bad visits", read.preimage(outside).points())
show(read.plot())
```

### Which visits fail for a shift of −2?

A[0] and A[1] request −2 and −1. These are mathematical addresses. Python's convention for indexing from the end would give a different program.

## 54 · Separate the colour planes

Compare packed and planar layouts on the same record domain. Inspect the physical image of the green field.

```python
green = ic.Set("{F[i,1]:0<=i<4}")
for expr in ("2i+f","4f+i"):
    layout = ic.Relation(f"{{ F[i,f]->B[{expr}] }}")
    print(layout.image(green).points())
```

### Which layout makes all four green samples adjacent?

The planar layout places them at 4 through 7. The packed layout places them at 1, 3, 5 and 7.

## 55 · Keep two uses distinct

Give two load tags the same owner and the same target. Project away the tag and count the surviving pairs.

```python
owner = ic.Relation("{L[0]->S[];L[1]->S[]}")
read = ic.Relation("{L[i]->X[0]:0<=i<2}")
print(read.wrap().count(), owner.T.then(read).wrap().count())
show(read.plot())
```

### What disappears when the tags are dropped?

The two distinct uses collapse into one S-to-X pair. The resulting relation records the location but loses the number and order of reads.

## 35 · Follow a runtime decision

Keep even samples and replace odd ones. At length four, list the operations selected by the branch relation. Compare this list with the flags required to make those decisions. Repeat with an empty input.

```python
length = 4
active = ic.Set(
    "[L] -> { Sample[i]:0<=i<6 and i<L }"
).bind(L=length)
choice = ic.Relation("""{
    Sample[i]->Keep[i]:i%2=0;
    Sample[i]->Replace[i]:i%2=1
}""").restrict(active)
print(choice.range().points())
show(choice.plot())
```

### May we drop the flag reads on the false branch?

No. The false branch still needs the decision. At length four there are four decisions and only two calls to Keep. Use the notebook to check the publication order explicitly.
