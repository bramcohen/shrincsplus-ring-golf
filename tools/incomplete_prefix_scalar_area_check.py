"""Check positive marker extraction and the shared area premium."""
from fractions import Fraction as F
from itertools import product

count = 0
for n in range(1, 5):
    for keys in product(range(3), repeat=n):
        for premium in (F(), F(1, 4)):
            for r in range(4):
                x = F(1, 5)
                def price(i):
                    return F(1, 2)**keys[i]*F(i+1, 16)
                def ceiling(o):
                    return max(price(i) for i in range(n) if keys[i] == o)
                direct = sum(2*F(i+1, 16)*premium*price(i)/x**r for i in range(n))
                assert direct <= 2*premium*sum(ceiling(o) for o in set(keys))/x**r
                count += 1
print(count, "marked area extraction comparisons checked")
