"""Check the exact shifted leaf expansion on the stored degree range."""
from fractions import Fraction as F

count = 0
for q in range(1, 11):
    M = [F(1+i, 1024) for i in range(q+1)]
    for c in range(q+3):
        for d in range(q+2):
            for b in range(q+2):
                leaf = M[d+b] if c <= d+b <= q else F()
                assert leaf == sum(M[e+c] for e in range(q+1-c) if d+b == e+c)
                count += 1
print(count, "shifted basis comparisons checked")
