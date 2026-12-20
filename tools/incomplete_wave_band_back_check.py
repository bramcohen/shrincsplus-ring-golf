"""Check all short-gap grouped classes using exact marker positions."""
from fractions import Fraction

count = 0
for inner in (0, 1):
    for d in range(2+inner, 9):
        start = inner << (d-1)
        stop = start + (1 << (d-1-inner))
        for h in (9, 10, 11):
            for y in range(1 << h, (2 << h)+1):
                price = Fraction()
                for age, lo, hi in ((d-1, start//2, stop//2+1), (d, start+1, stop)):
                    gap = h-age
                    low = (1024+lo) << gap
                    high = (1024+hi) << gap
                    u = (1024+y-low) % 2049
                    if low+u < high:
                        assert h != 9 or age == d-1
                    price += Fraction(len(range(low+u, high, 2049)), 2**gap)
                assert price <= Fraction(3 << d, 2048)
                count += 1
print(count, "short-gap position prices checked")
