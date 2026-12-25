"""Cross-check all nine warm books against direct strict rank counts."""

from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from Uniform2754WorkerThreeEarlyWords import losses, words
from Uniform2754WorkerThreeMenuRank import hist
from Uniform2754WorkerThreeSixRank import book

BASE = 1 << 560


def entrants(counts, mask, phase, start):
    """TraceGenerate.entrants, with the position-four term handled last."""
    stop = carry = 0
    for i in range(start, 4):
        if not (mask >> i & 1):
            stop += 16 * counts[0]
        stop += phase * 16 * counts[mask & (1 << i)]
        for j in range(i + 1, 5):
            if not (mask >> j & 1):
                count = counts[mask & ((1 << j) - (2 << i))]
                if j == 4:
                    carry += (2 << i) * count
                else:
                    stop += ((16 >> j) << i) * count
    return stop, carry


def row(counts, mask, phase, start):
    left = sum(
        (8 >> i) * counts[mask & ((1 << i) - 1)]
        for i in range(4)
        if not (mask >> i & 1)
    )
    s, c = entrants(counts, mask, phase, start)
    t, d = entrants(counts, mask, phase, max(start, 2))
    fields = (left, counts[mask], s, c, t, d)
    r = counts[0]
    limit = (32 + 16 * phase) * r
    assert left + counts[mask] <= 16 * r
    assert 0 <= t + d <= 2 * limit and 0 <= s + c - t - d <= 2 * limit
    assert sum(fields) <= 620000 < 1 << 20
    code = sum(z << (20 * j) for j, z in enumerate(fields))
    return code, s + c, sum(fields)


def read_bin(rows):
    """Pack 120-bit rows and 11-bit frequencies, then read the three forms."""
    codes = sum(code << (120 * j) for j, code in enumerate(rows))
    freqs = sum(f << (11 * j) for j, f in enumerate(rows.values()))
    out = Counter()
    for _ in rows:
        a = [(codes >> (20 * i)) % (1 << 20) for i in range(6)]
        forms = tuple(a[i] + BASE * a[i + 1] for i in (0, 2, 4))
        out[forms] += freqs % 2048
        codes >>= 120
        freqs >>= 11
    assert codes == freqs == 0
    return out


def check(index, catalogues):
    data = words(index)
    r = sum(data.values())
    assert r == (255, 1445, 2025)[index - 1]
    direct = [(losses(w, data), frequency) for w, frequency in data.items()]
    assert all(f[0] == r and min(f) >= 0 and max(f) <= r for f, _ in direct)
    total = 0
    for u, b, phase, start in catalogues:
        observed = hist() if b == 8 else book(u, b, phase)
        largest = combined = 0
        for mask in range(16):
            rows = Counter()
            for f, frequency in direct:
                code, full, mass = row(f, mask, phase, start)
                rows[code] += frequency
                largest = max(largest, full)
                combined = max(combined, mass)
            assert sum(rows.values()) == r < 2048
            if b == 8:
                expected = observed[mask]
            else:
                expected = Counter()
                for frequency, c, a, h in observed[mask]:
                    expected[c, a, h] += frequency
            assert read_bin(rows) == expected
            total += r
        print("book", u, b, phase, "largest full", largest, "combined", combined)
    return total


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions for this check")
    count = check(1, [(u, 1, p, a) for u, a in ((16, 3), (32, 2), (64, 1)) for p in (0, 2)])
    count += check(2, [(16, 7, p, 0) for p in (0, 2)])
    count += check(3, [(16, 8, 1, 0)])
    assert count == 16 * (6 * 255 + 2 * 1445 + 2025)
    assert 32 * 2025 * 620000**28 < 1 << 555 < BASE
    for q in range(29):
        assert 32 * 1445 * (256 * 1445) ** q < 1 << (19 * q + 18)
        assert 2025 * (256 * 2025) ** q < 1 << (19 * q + 16)
    print("books", 9, "bins", 144, "weighted rows", count)


if __name__ == "__main__":
    main()
