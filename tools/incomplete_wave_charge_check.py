"""Check grouping of both site powers and marked discounts by a late subset."""
from fractions import Fraction as F

from incomplete_terminal_round_check import marked, up


def test():
    count = 0
    for a in range(9):
        for h in range(1, 9):
            for r in range(h+1):
                if r == 1:
                    continue
                for l in range(h+1):
                    lags = [i % 4 if i < h-l else 4+i % 7 for i in range(h)]
                    for j in range(max(0, r-h+l), min(r, l)+1):
                        tagged = set(range(r-j)) | set(range(h-j, h))
                        x = F(1)
                        for i, lag in enumerate(lags):
                            x *= marked(a, r, lag) if i in tagged else 2**max(0, a-lag)
                        price = 2**((h-l)*a+l*max(0, a-4))
                        if j:
                            price *= up(r, F(1, 2**(max(0, 4-a)*(r-1))))**j
                        assert x <= price
                        count += 1
    print(count, "grouped site charges")


if __name__ == "__main__":
    test()
