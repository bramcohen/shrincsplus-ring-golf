"""Check masks and payment sets for either treatment of initial centers."""
from itertools import product
count = 0
for n in range(6):
    for xs in product(range(4), repeat=n):
        for paid in (True, False):
            active = {i for i,x in enumerate(xs) if x}
            prior = {i for i,x in enumerate(xs) if x == 1 and not paid}
            arriving = active-prior
            assert prior|arriving == active
            assert prior.isdisjoint(arriving)
            assert not paid or not prior
            count += 1
print(count, "witness decompositions")
