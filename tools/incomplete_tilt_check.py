"""Exact checks of fresh-factor removal, repeated owners and marked extraction."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import prod


def check(n, m, x):
    p = Q(3, 2048)
    sites = tuple(range(n))
    last = tuple(range(m))
    marks = [2**(i % 4)-1 for i in sites]
    delta = [Q(9,8)**(i+1)-1 for i in sites]
    price = [delta[i]*(1+x*marks[i]) for i in sites]
    def rate(a, i):
        return Q((a+2*i)%5, 1024)
    @lru_cache(None)
    def assign(a, s):
        if a == m:
            return p**len(s)
        return assign(a+1,s)+sum(rate(a,i)*assign(a+1,tuple(j for j in s if j!=i)) for i in s)
    def bonus(a):
        return 1+sum(rate(a,i)*price[i]/(1+p*price[i]) for i in sites)
    upper = prod(1+p*t for t in price)*prod(map(bonus,last))
    coeff = [0]*(n+1)
    for size in range(n+1):
        for s in combinations(sites,size):
            amount = assign(0,s)*prod(delta[i] for i in s)
            for r in range(size+1):
                coeff[r] += amount*sum(prod(marks[i] for i in t) for t in combinations(s,r))
    actual = sum(c*x**r for r,c in enumerate(coeff))
    assert actual <= upper
    if m <= 1:
        assert actual == upper
    if x == 0:
        assert coeff[0] == actual
    else:
        assert all(c <= upper/x**r for r,c in enumerate(coeff))


if __name__ == "__main__":
    count = 0
    for n in range(8):
        for m in range(5):
            for x in (Q(0),Q(1,16),Q(1),Q(7,2)):
                check(n,m,x)
                count += 1
    print(count, "exact tilt cases")
