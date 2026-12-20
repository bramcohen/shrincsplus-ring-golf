"""Direct versus factored uniform averages over target and helper columns."""
from itertools import product
from fractions import Fraction as F

bits = list(product(range(2),repeat=2))
digits = range(3)
columns = list(product(bits,digits))
for n in range(1,4):
    def test(t,xs):
        return all(any(t[0][i]==x[0][i] and t[1]<=x[1] for x in xs) for i in range(2))
    flat = sum(test(t,xs) for xs in product(columns,repeat=n) for t in columns)
    split = sum(test((a,r),list(zip(v,u))) for a in bits for v in product(bits,repeat=n)
                for r in digits for u in product(digits,repeat=n))
    assert F(flat,12**(n+1)) == F(split,4**(n+1)*3**(n+1))
print("three joint column measures")
