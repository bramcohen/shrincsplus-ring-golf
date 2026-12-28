"""Price and pack alternate pages with a common normalized state directory."""

from collections import defaultdict
from fractions import Fraction
from math import ceil
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from late_direct_pages import PRIME, blocks, field, fit, key, pages, replay, rounded, unpack
from late_direct_round_rates import quantized

BITS = (4, 4, 4, 5, 5, 5, 6, 7, 8, 8, 9, 10, 10, 10, 8, 8, 7, 6, 6, 6, 5, 5)


def ages(b):
    if not b:
        return ()
    if b in (1, 2, 10):
        return (1, 3)
    return (1,) if b % 2 else (1, 2, 3)


def policy(bits):
    def apply(b, kind, state, v):
        if not kind and state[1] not in ages(b):
            return 0, v
        shift = max(0, (v-1).bit_length()-bits)
        x = (shift << (bits-1)) + ((v-1) >> shift) + 1
        assert 0 < x < 1 << (bits+7)
        return x, quantized(v, bits)
    return apply


def normalize(b, state):
    i, age, k, x, y, z, tag = state
    family = 1 if b == 1 else 2 if b == 2 and age == 3 else 0
    return family, (i, age, k, x, y, (z+3)//4 if age < 3 else z, tag)


def restore(n, q):
    i, age, k, x, y, z, tag = unpack(q)
    if age < 3:
        z = min(4*z, n-k-x-y)
    return i, age, k, x, y, z, tag


def word(q):
    return (q[0] << 26) + key(q[1])


def directory(all_pages):
    seen = {}
    for n, stored in sorted(all_pages.items()):
        for (_, b, kind), rows in stored.items():
            if kind:
                continue
            for state in rows:
                q = normalize(b, state)
                assert restore(n, word(q)) == state
                seen.setdefault(q, n)
    keys = [word(q) for q in sorted(seen, key=lambda q: (q[0], q[1][:3], seen[q], q[1]))]
    idx = {q: j for j, q in enumerate(keys)}
    size, m, a, b, offsets, out = fit(keys, 28)
    ranks = blocks([idx[field(out, 28, j)] for j in range(size)], 14)
    return size, m, a, b, offsets, ranks, blocks(keys, 28)


def rank(index, n, block, state):
    size, m, a, b, offsets, ranks, keys = index
    q = word(normalize(block, state))
    g = (q*a % PRIME) % m
    j = (q*b % PRIME + field(offsets, 14, g)) % size
    r = field(ranks, 14, j)
    assert field(keys, 28, r) == q and restore(n, q) == state
    return r


def header_keys(b):
    for age in ages(b):
        for k in range(11 if age == 1 or b == 1 else 6):
            for i in (0, 1):
                yield i, age, k


def encode(index, n, b, rows):
    groups = defaultdict(dict)
    for state, x in rows.items():
        groups[state[:3]][rank(index, n, b, state)] = x
    headers = []
    size = 0
    body = 0
    for g in header_keys(b):
        entries = groups.pop(g, {})
        if not entries:
            headers.append(0)
            continue
        start = min(entries)
        length = max(entries)-start+1
        base = min(entries.values())-1
        width = (max(entries.values())-base).bit_length()
        assert length < 1024 and width < 16 and base < 2**17 and size < 2**19
        headers.append(start + (length << 14) + (width << 24) + (base << 28) + (size << 45))
        for j, x in entries.items():
            body += (x-base) << (size + (j-start)*width)
        size += length*width
    assert not groups
    payload = [(body >> s) & ((1 << 8208)-1) for s in range(0, size, 8192)]
    got = {}
    for (i, age, k), h in zip(header_keys(b), headers, strict=True):
        start, length = h % 16384, (h >> 14) % 1024
        width, base = (h >> 24) % 16, (h >> 28) % 131072
        for j in range(length):
            pos = (h >> 45) + j*width
            v = (payload[pos//8192] >> (pos % 8192)) % (1 << width)
            if v:
                state = restore(n, field(index[-1], 28, start+j))
                assert state[:3] == (i, age, k) and rank(index, n, b, state) == start+j
                got[state] = base+v
    assert got == rows
    return headers, payload


def measure(stored):
    index = directory(stored)
    size, m = index[:2]
    count, digits = 0, 0

    def cost(xs):
        return sum(max(1, (x.bit_length()+3)//4) for x in xs)

    digits += sum(cost(xs) for xs in index[4:]) + 24
    for n, d in stored.items():
        for (u, b, kind), rows in d.items():
            if not rows:
                continue
            count += len(rows)
            if kind:
                w = BITS[n-7]+7
                data = blocks([rows.get((i, k), 0) for k in range(n+1) for i in (0, 1)], w)
                assert all(field(data, w, 2*k+i) == x for (i, k), x in rows.items())
                digits += cost(data)
            else:
                heads, payload = encode(index, n, b, rows)
                digits += cost(blocks(heads, 64)) + cost(payload)
    print("Keys", size, "buckets", m, "values", count, "hex digits", digits)


def main(deck):
    _, caps, units = replay.costs()
    upper = rounded(deck)
    worst, high = Fraction(0), 0
    stored = {}
    for n, bits in enumerate(BITS, 7):
        amounts, stored[n] = pages(n, upper, policy(bits))
        assert len(amounts) == 3
        for u, amount in amounts.items():
            assert amount <= caps[u, n]
            worst = max(worst, Fraction(amount, caps[u, n]))
            high += ceil(units[u, n]*amount)
        print(n, bits, "bits", flush=True)
    total = high + 16_334_585 + 89_609_654 + 384_789_314
    assert total <= 1144*2**20
    print("Margin ppm", (1-worst)*10**6//1, "high", high, "total", total, "spare", 1144*2**20-total)
    measure(stored)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main(replay.R.generate(verify=True))
