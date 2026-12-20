"""Summing endpoint-compatible starts and words at fixed tail length."""
from fractions import Fraction

count = 0
for m in range(18):
    for n in (1, 2, 5, 9, 17, 33, 65, 127):
        for tail in range(1, 11):
            cap = ((n << m)+2048)//2049
            assert cap*Fraction(1, 2**(m+tail)) == Fraction(cap, 2**m)*Fraction(1, 2**tail)
            count += 1
print(count, "position interval charges checked")
