"""Check averaging with a shared price for all marks of a layout."""
from fractions import Fraction as F
from itertools import product

count = 0
for n in range(1, 5):
    for charges in product((F(), F(1, 4), F(1, 2)), repeat=n):
        for bits in range(6):
            price = 2*F(1, 2)**bits
            masses = [min(F(i+1, 10), c*price) for i, c in enumerate(charges)]
            assert sum(masses)/n <= price*sum(charges)/n
            count += 1
print(count, "layout charge comparisons checked")
