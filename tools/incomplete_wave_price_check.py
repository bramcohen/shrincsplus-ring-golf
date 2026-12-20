"""Check dropping theta and replacing a first lag by zero or four."""
from fractions import Fraction as F

from incomplete_terminal_round_check import marked, up


def test():
    total = 0
    for r in range(2, 29):
        for a in range(9):
            for i in range(11):
                for b in (0, 4):
                    if b > i:
                        continue
                    x = 2**max(a-b, 0)
                    assert 2**max(a-i, 0) <= x
                    assert marked(a, r, i) <= x*up(r, F(1, 2**(max(b-a, 0)*(r-1))))
                    total += 1
    print(total, "pairs of plain and marked lag bounds")


if __name__ == "__main__":
    test()
