"""Split assignment mass according to the use of a specified helper."""
from itertools import permutations
from math import prod

def charge(helpers, spots):
    return sum(prod(i+z+1 for i, z in zip(a, spots))
               for a in permutations(helpers, len(spots)))

count = 0
for q in range(1, 7):
    helpers = set(range(q))
    for n in range(q+2):
        spots = set(range(n))
        full = charge(helpers, spots)
        for i in helpers:
            rest = helpers-{i}
            assert full == charge(rest, spots)+sum(
                (i+z+1)*charge(rest, spots-{z}) for z in spots)
            count += 1
print(count, "helper splits checked")
