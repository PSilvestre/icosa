"""Draw a set.

Change the conditions of the set. Which points disappear if `i + j` must be odd?
"""

points = ic.Set("[N] -> { A[i,j] : 0 <= i <= j < N and (i + j) % 2 = 0 }")
print(points.cardinality()(N=8), "points")
show(points.plot(N=8))
