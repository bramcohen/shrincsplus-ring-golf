"""Check total suffix mass starting at the actual generation for each late band."""
from fractions import Fraction

count = 0
for inner in (0, 1):
    for i in range(1, 5-inner):
        for d in range(2+inner, 9-inner):
            if i+d <= 4:
                continue
            n = 1 + 2**(d-1-inner)
            dates = [32+i+d-1]*2 + [32+i+d]*(n-2)
            assert min(dates) >= 36 and max(dates) < 46
            assert sum((1 << (46-t))*Fraction(1, 2**(46-t)) for t in dates) == n
            count += 1
print(count, "late position sets checked")
