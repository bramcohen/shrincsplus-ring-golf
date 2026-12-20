"""Dropping helper names preserves all side inequalities on a valid trail."""
from itertools import product

count = 0
for n in range(6):
    for keys in product(range(3), repeat=n):
        for gap in range(4):
            xs = [(i*(gap+2), (i+1)*(gap+2), k) for i,k in enumerate(keys)]
            for trail in (xs, [(l,r) for l,r,_ in xs]):
                prev, pos = -1, 0
                for z in trail:
                    assert prev < z[0] <= pos+gap and pos < z[1]
                    prev, pos = pos+gap, z[1]
                assert pos == n*(gap+2)
            count += 1
print(count, "trail projection comparisons checked")
