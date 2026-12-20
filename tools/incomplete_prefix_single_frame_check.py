"""Check that different first frames charge each stopped weight at most once."""
from fractions import Fraction as F
from itertools import combinations

count = 0
for n in range(1, 8):
    for length in range(n+1):
        for frames in combinations(range(n), length):
            for actual in range(n+1):
                weight = F(1+actual, 128)
                total = sum(weight for f in frames if f == actual)
                assert total <= weight
                assert (total == weight) == (actual in frames)
                count += 1
print(count, "single frame comparisons checked")
