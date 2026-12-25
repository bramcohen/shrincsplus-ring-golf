"""Check the rank-loss factors after projecting onto the unpaid target digits."""
import argparse
from collections import Counter
from fractions import Fraction as Q
from math import prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from Uniform2754WorkerThreeRelease import words, loss


def joint(cls):
    # For each possible value of a target digit count strictly smaller helper digits.
    alphabet = words(cls)
    size = len(alphabet)
    below = []
    for col in zip(*alphabet):
        below.append({x: sum(y < x for y in col) for x in set(col)})
    result = {}
    for lost in range(1, 16):
        weights = [prod(below[d][word[d]] for d in range(4) if lost & (1 << d))
                   for word in alphabet]
        scale = size ** lost.bit_count()
        for paid in range(1, 16):
            if lost & ~paid:
                continue
            num, count = Counter(), Counter()
            for word, weight in zip(alphabet, weights):
                z = tuple(word[d] for d in range(4) if not paid & (1 << d))
                num[z] += weight
                count[z] += 1
            result[lost, paid] = max(Q(v, scale * count[z]) for z, v in num.items())
    return result


def run(show=False):
    triples = different = 0
    ratios = []
    for cls in range(3):
        table = joint(cls)
        assert len(table) == 3**4 - 2**4 == 65
        singles = {1 << d: loss(cls, d) for d in range(4)}
        for bit, value in singles.items():
            assert table[bit, 2 * bit - 1] == value
        for (lost, paid), value in table.items():
            assert 0 < value < 1 and not lost & ~paid
            bits = [x for x in singles if x & lost]
            # Paying another day coarsens the partition of target words.
            for d in range(4):
                assert table[lost, paid | (1 << d)] <= value
            if len(bits) > 1:
                same_mask = prod(table[x, paid] for x in bits)
                assert value <= same_mask
                ratios.append((value / same_mask, cls, lost, paid))
            if value > prod(singles[x] for x in bits):
                different += 1
            if show:
                print(cls, lost, paid, value.numerator, value.denominator)
            triples += 1
    assert (triples, len(ratios), different) == (195, 99, 62)
    assert min(ratios)[1:] == (0, 15, 15)
    assert max(ratios)[1:] == (2, 5, 5)
    if not show:
        print("rank factors", triples, "multiple losses", len(ratios))
        for label, (ratio, cls, lost, paid) in (("minimum", min(ratios)), ("maximum", max(ratios))):
            print(label, ratio, "class", cls, "lost", lost, "paid", paid)
        print("above product using only later digits", different)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for the rank check")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rows", action="store_true", help="print class, lost, paid, numerator and denominator")
    run(parser.parse_args().rows)
