"""Check different invoice choices inside each outline and aggregate ceilings."""
from fractions import Fraction as F
from itertools import product

count = 0
for q in range(1, 6):
    p = F(1, 25)
    M = [F(i+1, 128) for i in range(q+1)]
    for c in range(q+2):
        degrees = range(q+1-c)
        premium = max((M[e+c]/p**e for e in degrees), default=F())
        for keys in product(range(3), repeat=4):
            def a(o):
                return F(o+1, 64)
            def w(o, e):
                return F(e+o+1, 128)
            def local(i, o):
                return a(o)*premium if i%2 else sum(w(o,e)*M[e+c] for e in degrees)
            total = sum(2*F(i+1, 16)*local(i,o) for i,o in enumerate(keys))
            scalar = sum(a(o) for o in set(keys))
            terms = sum(sum(w(o,e) for o in set(keys))*M[e+c] for e in degrees)
            assert total <= 2*(scalar*premium+terms)
            count += 1
print(count, "mixed column comparisons checked")
