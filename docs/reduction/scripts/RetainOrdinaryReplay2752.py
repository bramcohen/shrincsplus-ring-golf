"""Check ordinary groups against each exact load-six forward expansion."""
from collections import Counter, defaultdict
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from RetainExactSix2752 import walk
from RetainOrdinaryShift2752 import shifted, scale


def compare(u, d, states, regular):
    sources = defaultdict(Counter)
    after, prior, max_bits = 0, 0, 0
    for (k, x, y, z, tx, ty, tz, inc), mass in states:
        assert k + x + y + z <= 6 and tz < 4 and (z or not tz)
        sources[k, x, y, tx, ty, inc][z, tz] += mass
        prior += comb(8 - k - x, 2)
    den, num = scale(u, d)
    observed = Counter()
    for (k, x, y, tx, ty, inc), weights in sources.items():
        n = 6 - k - x
        after += comb(n + 2, 2)
        masses = [[weights[z, t] for t in range(4 if z else 1)] for z in range(n - y + 1)]
        args = (den // 4096, num, masses, y, ty)
        bits = max(1, shifted(6, 0, *args).bit_length())
        max_bits = max(bits, max_bits)
        word = shifted(6, bits, *args)
        mask = (1 << bits) - 1
        for a in range(n + 1):
            rem = min(y, n - a)
            for e in range(a + 1):
                digit = (word >> (bits * (e + 7 * (a - e)))) & mask
                observed[k, x, rem, a, tx, ty if rem else 0, inc, 1, e] += digit
    expected = Counter()
    for key, mass in regular:
        expected[key] += mass
    assert observed == expected
    return len(states), len(sources), prior, after, max_bits


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for u in (16, 32, 64):
        previous = []
        for d, regular, _, _, states in walk(u):
            if d > 1:
                print(u, d, *compare(u, d, previous, regular), flush=True)
            previous = states
