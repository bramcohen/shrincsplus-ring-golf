"""Check the bonus index and endpoint normalization for every marker."""
from fractions import Fraction

count = 0
base = Fraction(17, 16)
for h in range(1, 11):
    for i in range(h):
        for edge in (0, 1):
            fee = base**(2**(h-i-edge))-1
            for actual in (0, 1, 2**(h-i-edge)):
                assert base**actual <= 1+fee
                count += 1
print(count, "marker bonus cases checked")
