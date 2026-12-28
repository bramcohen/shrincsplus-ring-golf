"""Outward rounding of nonzero channel rates in the shared late check."""

from fractions import Fraction
from math import ceil
from pathlib import Path
import sys
from types import SimpleNamespace

sys.path.insert(0, str(Path(__file__).resolve().parent))
from late_direct_shared import replay, solve


def quantized(v, bits):
    assert v > 0 and bits >= 2
    shift = max(0, (v - 1).bit_length() - bits)
    half = 1 << (bits - 1)
    code = shift * half + ((v - 1) >> shift) + 1
    assert 0 < code < (half << 10)
    q, r = divmod(code, half)
    y = code if q < 2 else (half + r) << (q - 1)
    assert v <= y and y * half <= v * (half + 1)
    return y


def rounded(deck, bits=12):
    def group(rows):
        merged = {}
        for *key, v in rows:
            key = tuple(key)
            merged[key] = merged.get(key, 0) + v
        return [(*key, quantized(v, bits)) for key, v in merged.items()]

    def table(t):
        return {k: group(rows) for k, rows in t.items()}

    return {
        f: SimpleNamespace(radix=d.radix, fine=table(d.fine), pool=table(d.pool))
        for f, d in deck.items()
    }


def check(deck, bits=12):
    _, caps, units = replay.costs()
    half = 1 << (bits - 1)
    worst = Fraction(991799, 10**6) * Fraction(half + 1, half)**11
    print("Analytic margin ppm", (1 - worst) * 10**6 // 1)
    data = rounded(deck, bits)
    count = sum(len(v) for d in data.values() for t in (d.fine, d.pool) for v in t.values())
    print("Nonzero codes", count, "payload hex digits before indexing", ceil(count*(bits+9)/4))
    totals = {}
    for n in replay.LOADS:
        it = solve(n, data, [0]*11)
        for _ in range(3):
            checkpoint, u, result = next(it)
            assert checkpoint == 0 and result <= caps[u, n]
            totals[u, n] = Fraction(result, caps[u, n]), ceil(units[u, n]*result)
        print("Load", n, "checked", flush=True)
    assert len(totals) == 66
    ratio, cell = max((q, k) for k, (q, _) in totals.items())
    assert ratio <= worst
    high = sum(t for _, t in totals.values())
    late = high + 16_334_585 + 89_609_654 + 384_789_314
    assert late <= 1144 * 2**20
    print("Minimum ppm", (1-ratio)*10**6//1, cell)
    print("High ticks", high, "late ticks", late, "remaining", 1144*2**20-late)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check(replay.R.generate(verify=True))
