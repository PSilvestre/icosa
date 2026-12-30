"""Tile a loop nest.

Change the tile sizes. The arrows show the order in which the instances run.
"""

domain = ic.Set("{ A[i,j] : 0 <= i,j < 6 }")
rows = ic.Relation("{ A[i,j] -> [i,j] }").restrict(domain)
schedule = ic.Schedule.from_map(ic.Problem(domain, []), rows)
tiled = schedule.edit([ic.Edit.tile([3, 2])])
print(tiled.loops())
before = tiled.map().lex_less_than(tiled.map())
show(domain.plot(arrows={"next": before - before.then(before)}))
