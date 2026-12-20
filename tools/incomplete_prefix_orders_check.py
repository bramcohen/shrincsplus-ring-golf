"""Compare ordered distinct labels with the factorial-weighted subset sum."""
from fractions import Fraction as F
from itertools import combinations, permutations
from math import factorial, prod

count = 0
for q in range(8):
    for n in range(q+2):
        price = [F(i+1, 11) for i in range(q)]
        total = sum(prod(s) for s in permutations(price, n))
        grouped = factorial(n)*sum(prod(s) for s in combinations(price, n))
        assert total == grouped
        count += 1
print(count, "ordered costs checked")
