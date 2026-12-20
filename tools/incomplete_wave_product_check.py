"""Check the fixed early and late name factors for a product of slot polynomials."""
from itertools import product, combinations
from math import factorial as fac


def p(j, l, e):
    return (j+1)*(l+2)+e if max(e, l) <= j else 0


def q(j, l, e):
    return j+2*l+3*e+1 if max(e, l) <= j else 0


def test():
    count = 0
    for a, b in product(range(6), repeat=2):
        j = a+b
        for l in range(j+1):
            left = 0
            for i, k, r in product(range(a+1), range(b+1), range(l+1)):
                term = fac(i)*fac(k)*p(i+k, r, i)*fac(a-i)*fac(b-k)*q(j-i-k, l-r, a-i)
                for _ in combinations(range(a), i):
                    for _ in combinations(range(b), k):
                        left += term
            right = fac(a)*fac(b)*sum(p(t, r, i)*q(j-t, l-r, a-i)
                                       for t, r, i in product(range(j+1), range(l+1), range(a+1)))
            assert left == right
            count += 1
    print(count, "products of labeled slot polynomials")


if __name__ == "__main__":
    test()
