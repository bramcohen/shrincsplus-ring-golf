"""First-pin completion, late assignment of labels and rank loss at the forced departure."""
import re
import sys
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import product
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from Uniform2754WorkerThreeHistory import P, pin


def completion(site, target):
    """The unique eleven-bit string reaching target, when it exists."""
    word = (target + site) % P
    return word if word < 2048 else None


def forced():
    for residue in range(P):
        word = completion(1, (residue - 1) % P)
        assert word == (residue if residue < 2048 else None)
        if word is not None:
            assert (2048 + word) % P == (residue - 1) % P
    total = excluded = 0
    for i in range(10):
        for p in range(1 << (11 - i)):
            first = p >> (10 - i)
            for x in range((1 << i) + 1):
                site = pin(i, x, p)
                word = completion(0, site)
                total += 1
                if word is None:
                    excluded += 1
                else:
                    assert word >> 10 == 1 - first
                # A center on the following date would need a ten-bit completion.
                assert (site - 1024 * first) % P >= 1024
    return total, excluded


@cache
def words(cls):
    name, n = (("top", 255), ("second", 255), ("middle", 1445))[cls]
    text = (HERE.parents[2] / "src" / "Alias29Alphabet.lean").read_text()
    bank = int(re.search(rf"def {name} : Nat := 0x([0-9a-fA-F]+)", text)[1], 16)
    return tuple(tuple((bank >> (16 * i + 4 * d)) & 15 for d in range(4)) for i in range(n))


@cache
def loss(cls, d):
    """Maximum rank-failure probability conditional on later target digits."""
    alphabet = words(cls)
    counts = Counter(w[d] for w in alphabet)
    below = {v: sum(n for u, n in counts.items() if u < v) for v in counts}
    num, den = Counter(), Counter()
    for word in alphabet:
        suffix = word[d + 1:]
        num[suffix] += below[word[d]]
        den[suffix] += len(alphabet)
    return max(Q(num[s], mass) for s, mass in den.items())


def labels():
    cases = 0
    for q in range(1, 30):
        for m in range(1, q + 1):
            for r in range(m):
                # The number assigned now is at most m-r. A single position
                # can first be chosen at age zero only before any earlier cuts.
                assert (m - r) * q <= m * (q - r)
                cases += 1
    return cases


def centered():
    cases = 0
    for d, ranks, leaves in product(range(4), range(16), range(16)):
        # A set bit in leaves means the ordinary path takes the sibling.
        ordinary = forced_hits = 0
        on_a = on_r = True
        for day in range(4):
            bit = 1 << day
            if on_a:
                if day == d or (leaves | ranks) & bit:
                    forced_hits |= bit
                on_a = day != d and not leaves & bit
            if on_r:
                if (leaves | ranks) & bit:
                    ordinary |= bit
                on_r = not leaves & bit
        event = not leaves & ((2 << d) - 1) and not ranks & (1 << d)
        assert not on_a and forced_hits < (2 << d)
        assert forced_hits & ~ordinary == (1 << d if event else 0)
        cases += 1
    return cases


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for the checks")
    counts = forced(), labels(), centered()
    assert counts == ((24572, 20), 4495, 1024)
    print("pin geometries and absent completions", *counts[0])
    print("label bounds and centered paths", counts[1], counts[2])
    for cls in range(3):
        print(cls, *(loss(cls, d) for d in range(4)))
