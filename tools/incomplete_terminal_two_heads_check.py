"""Reassemble a first word survivor with the second word center prefix."""
from itertools import product
count = 0
for bits in product(range(2), repeat=10):
    for start in range(4):
        for d in range(5):
            end = min(4, d+1)
            a = bits[start:4]
            b = bits[4:4+end]
            tail = bits[4+end:]
            assert a+b+tail == bits[start:]
            if d == 4:
                assert tail == bits[-2:]
            count += 1
print(count, "two-word heads")
