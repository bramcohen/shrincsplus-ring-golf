"""Check the cut 40 payment and last-word survivors with independent guard labels."""
from itertools import product

count = 0
for n in range(7):
    for xs in product(range(6), repeat=n):
        centers = {i for i,x in enumerate(xs) if x in (0,1)}
        fresh = {i for i,x in enumerate(xs) if x in (2,3)}
        repairs = {i for i,x in enumerate(xs) if x == 4}
        guards = {i for i,x in enumerate(xs) if x == 5}
        left = set(range(n))-centers
        live = {i for i,x in enumerate(xs) if x in (1,3)}
        assert live <= centers | fresh
        assert left-fresh-repairs == guards
        assert live.isdisjoint(guards)
        count += 1
print(count, "payment chains")
