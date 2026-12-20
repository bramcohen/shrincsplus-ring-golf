"""A subfamily of labeled histories is bounded by its own class mass."""
from collections import Counter
from itertools import product, permutations
from math import factorial


def test():
    count = 0
    for n in range(6):
        total = Counter()
        sub = Counter()
        for x in product(range(4), repeat=n):
            mask = 15
            for j in x:
                mask &= 15 ^ (1 << j)
            good = not any(mask & (1 << (j-1)) for j in x if j)
            key = (mask, good)
            total[key] += 1
            if sum(x) % 3 == 0:
                for perm in permutations(range(n)):
                    sub[key] += 1
        for key in total:
            assert sub[key] <= factorial(n)*total[key]
            count += 1
    print(count, "ordered subfamily comparisons")


if __name__ == "__main__":
    test()
