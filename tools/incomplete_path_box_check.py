"""Joint histories factor before imposing the regular event."""
from fractions import Fraction

count = 0
for n in range(1, 8):
    for a in range(n+1):
        for b in range(n+1):
            hits = sum(x < a and y < b for x in range(n) for y in range(n))
            for w in (0, 1, Fraction(3, 7)):
                assert w*Fraction(hits, n*n) == w*Fraction(a, n)*Fraction(b, n)
                count += 1
print(count, "weighted history products checked")
