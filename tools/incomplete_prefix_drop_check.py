"""Remove a fixed occupied spot and recover the original injection."""
from itertools import permutations
from math import prod
from fractions import Fraction as F

count = 0
for q in range(1, 7):
    for n in range(1, q+1):
        for a in permutations(range(q), n):
            for z, i in enumerate(a):
                b = a[:z]+a[z+1:]
                assert i not in b and b[:z]+(i,)+b[z:] == a
                rate = lambda j: F(a[j]+j+1, 17)
                assert prod(rate(j) for j in range(n)) == rate(z)*prod(
                    rate(j) for j in range(n) if j != z)
                count += 1
print(count, "injection removals checked")
