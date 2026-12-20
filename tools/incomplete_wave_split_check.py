"""Check labeled splits when the next price depends on the earlier count."""
from math import factorial as fac, comb
from itertools import product


def test():
    count = 0
    for a, b in product(range(7), repeat=2):
        for l in range(a+b+1):
            t = a+b

            def p(j, r, i):
                return (r+j+1)*(i+3) if max(i, r) <= j else 0

            def q(load, j, r, i):
                return load**2+i*r+1 if max(i, r) <= j else 0

            x = sum(comb(a, i)*comb(b, k)*fac(i)*fac(k)*p(i+k, r, i)
                    *fac(a-i)*fac(b-k)*q(i+k, t-i-k, l-r, a-i)
                    for i, k, r in product(range(a+1), range(b+1), range(l+1)))
            y = fac(a)*fac(b)*sum(p(j, r, i)*q(j, t-j, l-r, a-i)
                                   for j, r, i in product(range(t+1), range(l+1), range(a+1)))
            assert x == y
            count += 1
    print(count, "load-dependent splits")


if __name__ == "__main__":
    test()
