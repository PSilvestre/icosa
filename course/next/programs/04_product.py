"""Dependences of a polynomial product.

Reverse `j` in the new order: `[1,i,-j]`. Is this order allowed?
"""

domain = ic.Set("{ S[i] : 0 <= i <= 6; T[i,j] : 0 <= i,j <= 3 }")
schedule = ic.Relation("{ S[i] -> [0,i,0]; T[i,j] -> [1,i,j] }").restrict(domain)
updates = ic.Relation("{ S[i] -> Z[i]; T[i,j] -> Z[i+j] }").restrict(domain)
products = ic.Set("{ T[i,j] : 0 <= i,j <= 3 }")
facts = ic.Accesses(must_writes=updates, reads=updates.restrict(products)).analyze(
    domain, ic.Times(schedule)
)
flow = facts.raw.restrict(products, products)

new = ic.Relation("{ S[i] -> [0,i,0]; T[i,j] -> [1,j,i] }").restrict(domain)
violated = flow - new.lex_less_than(new)
print(len(violated.pairs()), "violated dependences")
show(products.plot(arrows={"flow": flow, "violated": violated}))
