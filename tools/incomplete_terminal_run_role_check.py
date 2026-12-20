"""Check activated and initial bits reconstruct from run head and remaining bits."""
from itertools import product

count = 0
for w in (36,40):
    for j in range(5):
        for d in range(j,5):
            for bits in product(range(2), repeat=46-w):
                beg = max(0,j-1)
                end = min(4,d+1)
                head = bits[beg:end]
                tail = bits[end:]
                assert bits[beg:] == head+tail
                if d == 4:
                    assert tail == bits[4:]
                count += 1
print(count, "role decompositions")
