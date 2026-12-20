"""Check that summing all generated outlines covers the filtered set price."""
from fractions import Fraction as F
from itertools import product

count = 0
for n in range(7):
    for tags in product(range(3), repeat=n):
        for m in range(3):
            def weight(o):
                return F(o+1, 128)
            def marked(o):
                return weight(o) if o >= m else 0
            assert sum(weight(o) for o in set(tags) if o >= m) <= sum(map(marked,tags))
            count += 1
print(count, "filtered enumeration prices checked")
