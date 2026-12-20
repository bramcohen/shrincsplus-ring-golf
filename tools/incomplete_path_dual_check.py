"""Check the per-helper correction for a variable terminal discount."""
from itertools import product

count = 0
for h in range(5):
    for w, m, c in product(range(9), range(17), range(2**h+1)):
        for y in range(c+1):
            assert w*(2**h-y)+m*y <= w*2**h+max(0, m-w)*c
            count += 1
print(count, "discount corrections checked")
