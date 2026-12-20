"""Check the area product after replacing names with their outline ranks."""
from fractions import Fraction as F
from itertools import product
from math import prod

p = F(1, 25)
count = 0
for n in range(6):
    for keys in product(range(3), repeat=n):
        names = list(dict.fromkeys(keys))
        route = [(i%3, (i%3+k)%2) for i,k in enumerate(keys)]
        for start in range(3):
            def bump(z):
                return 1+F(z[0]+z[1]+start, 128)
            tags = list(zip(route, map(names.index, keys)))
            direct = [max(z for z,k in zip(route,keys) if k == i) for i in names]
            ranked = [max(z for z,k in tags if k == r) for r in range(len(names))]
            assert p**len(names)*prod(map(bump,direct)) == p**len(set(keys))*prod(map(bump,ranked))
            count += 1
print(count, "outline area comparisons checked")
