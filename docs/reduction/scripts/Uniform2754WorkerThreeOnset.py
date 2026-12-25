"""Exact local example and last-day inequalities for the onset block."""
import re
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from pathlib import Path


def second_words():
    text = (Path(__file__).resolve().parents[3] / "src" / "Alias29Alphabet.lean").read_text()
    bank = int(re.search(r"def second : Nat := 0x([0-9a-fA-F]+)", text)[1], 16)
    return Counter(((bank >> (16 * i + 8)) & 15, (bank >> (16 * i + 12)) & 15)
                   for i in range(255))


@cache
def avoid(rank, mask):
    """One abstract helper, all-off start. Bit d corresponds to physical day 4+d."""
    away, here = 1, 0
    for d in range(1, 4):
        hit = 0 if mask & (1 << d) else 1
        stay = 0 if mask & rank & (1 << d) else 1
        away, here = ((2045 + 2 * hit) * away + 1024 * hit * here,
                      away + 1024 * stay * here)
    return away + here


def abstract():
    words = second_words()
    assert sum(words.values()) == 255
    cold = Q(5 * 4, 2048**2)
    warm = cold / 4
    price = Q(0)
    for (x, y), weight in words.items():
        counts = Counter()
        for (u, v), freq in words.items():
            counts[4 * (u >= x) + 8 * (v >= y)] += freq
        for mask in range(16):
            size = mask.bit_count()
            numerator = sum(n * avoid(r, mask) for r, n in counts.items())
            p = Q(numerator, 255 * 2048**3)
            price += weight * p**5 * (cold - 1)**size * (1 + (4 - size) * warm)
    return price / 255


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions for the onset checks")
    physical = 24 * Q(1, 2016)**3 * (1 - Q(3, 2016)) / 32
    price = abstract()
    assert 0 < price < Q(136, 10**13) < Q(913, 10**13) < physical
    assert 4 * physical > 27 * price
    print("physical lower", physical)
    print("abstract", price)
    a = Q(1, 1024)
    z = Q(1, 1920) / (1 - a / 2)
    p = a / (1 - a / 2)
    for m in range(29):
        assert m * z + m * (m - 1) * z**2 <= 1 - (1 - p)**m
    print("last day", 29)


if __name__ == "__main__":
    main()
