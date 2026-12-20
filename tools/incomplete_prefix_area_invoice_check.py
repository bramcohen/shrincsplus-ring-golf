"""Compare normalized marked invoices after extraction with the area limit."""
from fractions import Fraction as F

count = 0
for n in range(6):
    for r in range(7):
        for p in (F(), F(1, 1024), F(1, 5)):
            for x in (F(1, 25), F(3, 25), F(1, 5)):
                area = F(n, 16)
                marker = F(r+1, 32)
                subtotal = sum((area*x**r*marker/6 for _ in range(n)), F())
                assert 2*p*subtotal/x**r <= 2*(p*area)*marker
                count += 1
print(count, "normalized area comparisons checked")
