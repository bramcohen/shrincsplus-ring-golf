"""Check restricting nonnegative scalar and degree invoices to a smaller cover."""
from fractions import Fraction as F
from itertools import product
count = 0
for n in range(7):
    for selected in product(range(2),repeat=n):
        def price(i,e):
            return F((i+1)*(e+1),128) if (i+e)%2 else F()
        for e in range(7):
            total = sum(price(i,e) for i in range(n))
            assert sum(price(i,e) for i in range(n) if selected[i]) <= total
            count += 1
print(count, "restricted invoice coefficients checked")
