"""Check slot and generation numbering through full and fractional choices."""
from fractions import Fraction


def check():
    count = 0
    for inner in (False, True):
        start = 2 + int(inner)
        for last in range(start, 9):
            for slot in range(1, 5):
                widths = [(2**(10-j) - 2**(9-last), 1+2**(j-1-int(inner)))
                          for j in range(start, last+1)]
                for consumed in range(len(widths)+1):
                    suffix = widths[consumed:]
                    for need in (1, 17, 256, 512):
                        tagged = [(slot, inner, j, Fraction(min(need, w), need)*sites)
                                  for j, (w, sites) in enumerate(suffix, start+consumed)]
                        assert sum(t[3] for t in tagged) == sum(
                            Fraction(min(need, 2**(10-j)-2**(9-last)), need)
                            * (1+2**(j-1-int(inner))) for j in range(start+consumed, last+1))
                        count += 1
    print(count, "fractional suffixes")


if __name__ == "__main__":
    check()
