"""Check first-use factors against the physical cut parameters using exact rationals."""
from fractions import Fraction


def check():
    count = 0
    for offset in range(18):
        # Both orientations differ from this map by a translation.
        assert len({(y << offset) % 2049 for y in range(2049)}) == 2049
    for cut in range(28, 45, 4):
        for t in range(2, 29):
            if cut - t < 14 or (cut == 40 and t > 23):
                continue
            a = t + 22 - cut
            for c in range(cut, 46):
                i = c - cut
                base = Fraction(2) ** (max(0, a - i) - 11)
                theta = Fraction(1, 2 ** min(2, max(0, a - i)))
                for j in range(min(10, 35 - t)):
                    end = t + 11 + j
                    x = (2**j - 1) * Fraction(2) ** (min(0, a) - max(0, i - max(0, a)))
                    assert x == Fraction(2**j - 1, 2 ** max(0, c - (t + 22)))
                    restoration = 2 ** max(0, end - c)
                    point = Fraction(restoration, 2 ** min(11, max(0, c - end)))
                    assert point <= base * (1 + x)
                    assert Fraction(restoration, 2048) <= base * theta
                    count += 1
    assert count == 8668
    print(f"Checked {count} timings and 18 affine permutations")


if __name__ == "__main__":
    check()
