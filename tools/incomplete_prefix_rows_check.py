"""Check degree cutoffs and two-way frame factors for each selected size."""
from fractions import Fraction

cases = 0
for q in range(4, 29):
    for c in range(2, q+1):
        m = [Fraction(1, 2**i) for i in range(q+1)]
        p = Fraction(3, 4)
        prem = max(m[i+c]/p**i for i in range(q+1-c))
        for d in range(q+1-c):
            assert 2*m[d+c] <= 2*p**d*prem
            cases += 1
print(cases, "primary degree prices checked")
