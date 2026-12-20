"""Check the complete prefix mass and exchange of the finite averages."""
from itertools import product
from fractions import Fraction

count = 0
for b in (36,40):
    prefixes = list(product(range(2),repeat=44-b))
    draws = list(product(range(3),repeat=3))
    def value(xs,d):
        return sum(xs)*(d[0]+1)*(d[1]+d[2])
    a = sum(sum(value(xs,d) for xs in prefixes) for d in draws)
    c = sum(sum(value(xs,d) for d in draws) for xs in prefixes)
    assert a == c
    assert sum(Fraction(1,2**len(xs)) for xs in prefixes) == 1
    count += len(prefixes)*len(draws)
print(count, "averaged prefix charges")
