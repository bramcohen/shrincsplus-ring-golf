"""Check both central return prices against every permitted gap at 28 and 32."""
from fractions import Fraction

count = 0
for b in (28, 32):
    for i in range(1, 5):
        for inner in (False, True):
            if inner and i == 4:
                continue
            for lag in range(46-b-4):
                age = 4-i+lag
                if age < 9+inner:
                    continue
                charge = sum(Fraction(((1 << (age-d))+2048)//2049, 2**(age-d))
                             for d in range(1+inner))
                fee = Fraction(3, 512) if inner else Fraction(1, 2**(9-max(0, b+i-35)))
                assert charge <= fee
                count += 1
print(count, "central return charges checked")
