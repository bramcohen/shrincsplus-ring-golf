"""Check degree prices are monotone in the number of available steps."""
from fractions import Fraction as F
count = 0
for stop in range(6):
    for e in range(8):
        def fee(n,r,i):
            x = int(r == stop and i == e)
            if not n:
                return x
            return x + sum(fee(n-1,s,i+1) + F(s,32)*fee(n-1,s,i) for s in range(r+1,stop+1))
        for i in range(4):
            values = [fee(n,0,i) for n in range(7)]
            assert values == sorted(values)
            count += 1
print(count, "coefficient budget checks")
