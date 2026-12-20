"""Check the split of a nonnegative two-side sum with a combined length cap."""
from fractions import Fraction as F
from itertools import product

count = 0
for n in range(6):
    trails = [a for k in range(n+1) for a in product(range(2), repeat=k)]
    def weight(a):
        return F(1+sum(a), 8**len(a))
    for fuel in range(n+1):
        left = [a for a in trails if len(a) <= fuel]
        actual = sum(weight(a)*weight(b) for a in left for b in trails if len(a)+len(b) <= fuel)
        assert actual <= sum(map(weight,left))**2
        count += 1
print(count, "length-constrained side comparisons checked")
