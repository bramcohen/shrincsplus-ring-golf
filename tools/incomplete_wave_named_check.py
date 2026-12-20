"""Compare all partitions mapping to each target with its ordered charge."""
from collections import Counter
from fractions import Fraction
from math import comb, factorial as fac


def check():
    seen = Counter()
    packed = Counter()
    for merge in (False, True):
        for k in range(3):
            for a in range(k, 7):
                for j in range(7-a):
                    for e in range(j+1):
                        for x in range(7-a-j):
                            for y in range(7-a-j-x):
                                u = j-e+x+(y if merge else 0)
                                c = 0 if merge else y
                                s = merge, k, a-k+e, u, c
                                ways = comb(s[2], e)*comb(u, j-e)*comb(u-j+e, x)
                                price = sum(Fraction(i+1, a+j+x+y+1) for i in range(a+1))
                                seen[s] += (ways * fac(a-k) * fac(e) * fac(j-e)
                                            * fac(x) * fac(y) * price)
                                packed[s] += fac(s[2]) * fac(u) * fac(c) * price
    assert seen == packed
    print(len(seen), "target states")


if __name__ == "__main__":
    check()
