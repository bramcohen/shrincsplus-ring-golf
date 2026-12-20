"""Exact early-cut chord checks. Keep the eighth-root grid shared with terminal."""
from fractions import Fraction as F

from incomplete_terminal_round_check import up, marked


def check():
    count = 0
    for r in range(2, 29):
        lo, hi = (4, 6) if r < 4 else (6, 7) if r < 8 else (7, 8)
        m, w = r * (hi - lo), 8 * (r - 1) - r * lo
        assert up(r, F(1)) == 1
        for d in range(1, 5):
            for j in range(1, r + 1):
                x = marked(0, r, d)
                low = up(8, F(1, 2**(d*j*lo)))
                high = up(8, F(1, 2**(d*j*hi)))
                assert x**(j*m) <= low**(m-w) * high**w, (r, d, j)
                count += 1
    print(count, "wave chords and 27 unit prices")


if __name__ == "__main__":
    check()
