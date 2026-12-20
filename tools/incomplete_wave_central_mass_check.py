"""Single central repair tests with and without a prescribed silent turn."""
from fractions import Fraction

count = 0
for b in (28, 32):
    for i in range(1, 5):
        for inner in (False, True):
            if inner and i == 4:
                continue
            total = 0
            for d in range(1+inner):
                silent = inner and d == 0
                date = b+i+d
                total += Fraction(2**(i+d)*2**(46-date-silent), 2**(46-b))
            assert total == (Fraction(3, 2) if inner else 1)
            count += 1
print(count, "central charges checked")
