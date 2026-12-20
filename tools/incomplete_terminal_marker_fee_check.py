"""Check the earliest priced lag for every depth of a valid single or multi-mark repair."""
from fractions import Fraction as Q
cases=0
for B in (36,40):
    for a in range(9):
        for j in range(B,44):
            for m in range(1,29):
                early=j+1-B+(m>1)
                for depth in range(int(m>1),45-j):
                    lag=j+1-B+depth
                    length=46-(j+1+depth)
                    assert early<=lag<=9
                    for price in (lambda i:2**max(0,a-i),lambda i:Q(1,2**i)):
                        assert 2**length*Q(price(lag),2**length) <= price(early)
                        cases+=1
print(cases,"repair marker charges")
