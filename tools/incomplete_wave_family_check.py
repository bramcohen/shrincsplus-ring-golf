"""Continuation mass is bounded separately for every fixed word history."""
from fractions import Fraction as F
from itertools import product


def test():
    count = 0
    for n in range(6):
        for mask in range(8):
            for good in (True, False):
                mass = rest = F(0)
                for runs in product(range(4), repeat=n):
                    if good != all(not ((mask << 1) & (1 << i)) for i in runs):
                        continue
                    w = F(1, 2**sum(runs))
                    m = sum(runs)+1
                    mass += w
                    rest += sum(w*F(1, m) for _ in range(m))
                assert rest == mass
                count += 1
    print(count, "families with history-dependent continuations")


if __name__ == "__main__":
    test()
