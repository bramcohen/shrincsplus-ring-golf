"""Factor the common target and fair bits for each class of fresh histories."""
from fractions import Fraction as F
from itertools import product


def test():
    count = 0
    for radix in (3, 5):
        for n in range(4):
            for xs in product(range(4), repeat=n):
                bits = F(1, 2**sum(1+x for x in xs))
                for ys in product(range(2), repeat=n):
                    total = F(0)
                    rank = F(0)
                    for t in range(radix):
                        a = b = F(1, radix)
                        for x, y in zip(xs, ys):
                            p = F(t if y else radix-t, radix)
                            a *= p*F(1, 2**(x+1))
                            b *= p
                        total += a
                        rank += b
                    assert total == rank*bits
                    count += 1
    print(count, "conditional run prices")


if __name__ == "__main__":
    test()
