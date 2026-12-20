"""Check the one-pattern ledger inequality after the history sum."""
from fractions import Fraction as F
from itertools import permutations, combinations
from math import factorial, prod

count = 0
for q in range(1, 7):
    for d in range(q+1):
        rates = [[F(1+i*j, 2048) for i in range(q)] for j in range(3)]
        mass = [F(i+1, 9) for i in range(3)]
        charge = sum(sum(a*prod(r[i] for i in xs) for a, r in zip(mass, rates))
                     for xs in permutations(range(q), d) if sum(xs) % 2 == 0)
        moment = sum(a*factorial(d)*sum(prod(s) for s in combinations(r, d))
                     for a, r in zip(mass, rates))
        for weight in (0, F(3, 5), 1):
            assert weight*charge <= weight*moment
            count += 1
print(count, "plan and ledger comparisons checked")
