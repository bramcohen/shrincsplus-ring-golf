"""Check the normalized area comparison after adding unrepresented outlines."""
from fractions import Fraction as F
from itertools import combinations

count = 0
for n in range(7):
    for size in range(n+1):
        for active in combinations(range(n), size):
            for r in range(4):
                for x in (F(1, 25), F(1, 5)):
                    values = [F(i+1, 64)*x**r for i in range(n)]
                    total = sum(values, F())
                    area = total/x**r
                    assert sum(values[i] for i in active) <= area*x**r
                    count += 1
print(count, "area cover comparisons checked")
