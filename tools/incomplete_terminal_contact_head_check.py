"""Recover the full role from an arrival, its forced prefix and suffix."""
from itertools import product

count = 0
for w in (36, 40):
    for i in range(4):
        for kind in ('visit', 'send', 'enter'):
            for d in (range(i+1, 5) if kind == 'enter' else (i,)):
                for bits in product(range(2), repeat=46-w):
                    cut = min(d+1, 4)
                    head = (bits[i],)+bits[i+1:cut]
                    assert head + bits[cut:] == bits[i:]
                    assert len(head) == 1+(cut-i-1)
                    count += 1
print(count, "arrival heads")
