"""Compare continuation sums across labeled survivor histories."""
from itertools import combinations
from fractions import Fraction
from math import comb, factorial


def check():
    cases = 0
    for a in range(8):
        owners = set(range(a))
        for i in range(a + 1):
            for survivors in combinations(owners, i):
                departed = owners.difference(survivors)
                assert len(departed) == a - i
                for ret in (256, 512):
                    for x in range(3):
                        rows = [Fraction(factorial(x), (r + 1) * ret ** r)
                                for r in range(a + 1) for _ in combinations(departed, r)]
                        assert sum(rows) == factorial(x) * sum(
                            Fraction(comb(a - i, r), (r + 1) * ret ** r)
                            for r in range(a - i + 1))
                        cases += 1
    print(cases, "histories checked")


if __name__ == "__main__":
    check()
