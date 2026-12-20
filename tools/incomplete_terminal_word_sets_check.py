"""Split all terminal slots at the word boundary and recombine owner sets."""
from itertools import product

count = 0
for start in (36, 40):
    for size in range(6):
        for assignment in product(range(start, 46), repeat=size):
            masks = [sum(1 << i for i in range(4) if w+i in assignment)
                     for w in (36, 40)]
            left, right = [{j for j, a in enumerate(assignment)
                            if w <= a < w+4 and mask & (1 << (a-w))}
                           for w, mask in zip((36, 40), masks)]
            assert left.isdisjoint(right)
            assert left | right == {j for j, a in enumerate(assignment) if a < 44}
            assert start == 36 or not left
            count += 1
print(count, "two-word partitions")
