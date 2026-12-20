"""Compare per-outline invoices with totals of scalar and degree coefficients."""
from fractions import Fraction as F

count = 0
for q in range(1, 9):
    for c in range(q+2):
        for n in range(7):
            M = [F(i+1, 64) for i in range(q+1)]
            degrees = range(q+1-c)
            p = F(1, 25)
            premium = max((M[e+c]/p**e for e in degrees), default=F())
            def scalar(i):
                return F(i+1, 64) if i%2 else F()
            def coeff(i, e):
                return F(i+e+1, 256) if i%2 == 0 else F()
            direct = sum(scalar(i)*premium+sum(coeff(i,e)*M[e+c] for e in degrees)
                         for i in range(n))
            total = sum(map(scalar, range(n)))*premium + sum(
                sum(coeff(i,e) for i in range(n))*M[e+c] for e in degrees)
            assert direct == total
            count += 1
print(count, "mixed invoice comparisons checked")
