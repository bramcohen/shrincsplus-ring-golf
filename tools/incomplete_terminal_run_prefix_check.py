"""Exhaust run prefix lengths and suffix masses at both terminal words."""
from fractions import Fraction
from itertools import product

count = 0
for w in (36, 40):
    for start in range(5):
        for d in range(start,5):
            length = min(4,d+1)-start
            paid = length+int(start>0)
            remaining = 46-w-start-length
            for bs in product(range(2), repeat=4):
                pre = tuple(bs[i] ^ (i == d) for i in range(start,start+length))
                if start:
                    pre = (bs[start-1],) + pre
                assert len(pre) == paid
                assert Fraction(2**remaining, 2**(remaining+len(pre))) == Fraction(1,2**paid)
                if d == 4:
                    assert remaining == 46-(w+4)
                count += 1
print(count, "forced prefixes")
