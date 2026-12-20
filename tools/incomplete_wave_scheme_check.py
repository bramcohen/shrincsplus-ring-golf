"""Compare direct labeled compositions against their polynomial convolution."""
from fractions import Fraction
from itertools import combinations
from math import factorial as fac


def subsets(s):
    for i in range(len(s)+1):
        for t in combinations(s, i):
            yield set(t)


def check():
    count = 0
    for a in range(5):
        for b in range(5):
            for l in range(a+b+1):
                for load in range(4):
                    def price(j, r, i, p):
                        if r > j or i > j:
                            return 0
                        return Fraction((1+p)*(1+r), fac(j)*(1+i))
                    raw = 0
                    for e in subsets(range(a)):
                        for f in subsets(range(b)):
                            i, k = len(e), len(f)
                            j = i+k
                            for r in range(l+1):
                                raw += (fac(i)*fac(k)*price(j, r, i, load) * fac(a-i)*fac(b-k)
                                        * price(a+b-j, l-r, a-i, load+j))
                    packed = fac(a)*fac(b)*sum(
                        price(j, r, i, load)*price(a+b-j, l-r, a-i, load+j)
                        for j in range(a+b+1) for r in range(l+1) for i in range(a+1))
                    assert raw == packed
                    count += 1
    print(count, "dependent compositions")


if __name__ == "__main__":
    check()
