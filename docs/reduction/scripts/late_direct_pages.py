"""Replay the page grid against the indexed rounded rate banks."""

from functools import cache
from fractions import Fraction
from math import ceil, comb
from pathlib import Path
import sys
from types import SimpleNamespace

sys.path.insert(0, str(Path(__file__).resolve().parent))
from late_direct_blocks import blocks, field
from late_direct_rate_layout import compact, layout, code, decode, replay

PRIME = 2147483647


def key(state):
    i, age, k, x, y, z, t = state
    assert i in (0, 1) and 1 <= age <= 3
    assert 0 <= k < 32 and 0 <= x < 32 and 0 <= y < 32 and 0 <= z < 32
    assert t in (0, 2, 6, 8, 18, 20, 24, 26)
    tags = t % 3 // 2 + 2*(t//3 % 3 // 2) + 4*(t//9 // 2)
    return i + (age << 1) + (k << 3) + (x << 8) + (y << 13) + (z << 18) + (tags << 23)


def unpack(q):
    t = 2*((q >> 23) & 1) + 6*((q >> 24) & 1) + 18*((q >> 25) & 1)
    return (q & 1, (q >> 1) & 3, (q >> 3) & 31, (q >> 8) & 31,
            (q >> 13) & 31, (q >> 18) & 31, t)


def fit(keys, width=26):
    size = len(keys)
    buckets = (size+2)//3
    assert 0 < size < 16384
    for attempt in range(1, 1001):
        a = 1 + (987259337*attempt) % (PRIME-1)
        b = 1 + (37300997*attempt) % (PRIME-1)
        groups = [[] for _ in range(buckets)]
        for q in keys:
            groups[q*a % PRIME % buckets].append(q)
        offsets = [0]*buckets
        order = [0]*size
        free = list(range(size))
        where = list(range(size))
        second = [[q*b % PRIME % size for q in g] for g in groups]
        if any(len(set(h)) != len(h) for h in second):
            continue
        for j in sorted(range(buckets), key=lambda j: -len(groups[j])):
            group = groups[j]
            if not group:
                continue
            hashes = second[j]
            if len(group) == 1:
                t = free.pop()
                offsets[j] = (t-hashes[0]) % size
                order[t] = group[0]
                continue
            for t in free:
                shift = (t-hashes[0]) % size
                if all(not order[(x+shift) % size] for x in hashes[1:]):
                    break
            else:
                break
            offsets[j] = shift
            for q, x in zip(group, hashes):
                t = (x+shift) % size
                order[t] = q
                last = free.pop()
                if t != last:
                    free[where[t]] = last
                    where[last] = where[t]
        else:
            assert not free
            return size, buckets, a, b, blocks(offsets, 14), blocks(order, width)
    raise RuntimeError(f"No displacement map for {size} keys")


def position(index, state):
    size, buckets, a, b, offsets, order = index
    q = key(state)
    g = (q*a % PRIME) % buckets
    j = (q*b % PRIME + field(offsets, 14, g)) % size
    assert unpack(field(order, 26, j)) == state
    return j


def rounded(deck):
    rows = compact(deck)
    fine = layout(rows, False)
    pool = layout(rows, True)
    return {f: SimpleNamespace(radix=d.radix, fine=fine[f], pool=pool[f])
            for f, d in rows.items()}


def pages(n, deck, policy=None):
    unit = 1 << (38*n-151)
    stored = {}

    def step(u, b, following):
        def wrap(kind, f):
            rows = stored[u, b, kind] = {}

            @cache
            def row(*state):
                v = f(*state)
                assert v % unit == 0
                if policy is not None:
                    x, y = policy(b, kind, state, v//unit)
                    if x:
                        rows[state] = x
                    assert v <= y*unit
                    return y*unit
                x = code(v//unit + 1)
                assert x < 2**19
                rows[state] = x
                return decode(x)*unit

            return row

        return tuple(wrap(j, f) for j, f in enumerate(replay.S.advance(n, u, b, deck, following)))

    common = None
    for b in range(10, 1, -1):
        common = step(16, b, common)
    openings = {}
    for u in (16, 32, 64):
        root = step(u, 0, step(u, 1, common))[0]
        openings[u] = sum(comb(n, k)*(u-1)**(n-k)*root(0, 3, k, 0, 0, 0, 0)
                          for k in range(n+1))
    return openings, stored


def pack(n, stored):
    directory = {}
    records = {}
    for (u, b, kind), rows in stored.items():
        if kind:
            continue
        keys = tuple(sorted(map(key, rows)))
        if keys not in directory:
            directory[keys] = fit(keys)
        idx = directory[keys]
        values = [0]*idx[0]
        for state, value in rows.items():
            values[position(idx, state)] = value
        assert all(values)
        fine = blocks(values, 19)
        assert all(field(fine, 19, position(idx, s)) == x for s, x in rows.items())
        pooled = stored[u, b, 1]
        values = [pooled.get((i, k), 0) for k in range(n+1) for i in (0, 1)]
        pool = blocks(values, 19)
        assert all(field(pool, 19, 2*k+i) == x for (i, k), x in pooled.items())
        records[u, b] = idx, fine, pool
    return list(directory.values()), records


def main(deck):
    _, caps, units = replay.costs()
    upper = rounded(deck)
    worst, high, count, bits, cells = Fraction(0), 0, 0, 0, 0
    for n in range(7, 29):
        amounts, stored = pages(n, upper)
        indices, records = pack(n, stored)
        for u, amount in amounts.items():
            assert amount <= caps[u, n]
            worst = max(worst, Fraction(amount, caps[u, n]))
            high += ceil(units[u, n]*amount)
            cells += 1
        bits += sum(26*size + 14*buckets + 96 for size, buckets, *_ in indices)
        bits += sum(19*(idx[0]+2*(n+1)) for idx, _, _ in records.values())
        count += sum(map(len, stored.values()))
        print(n, len(indices), count, (bits+3)//4, flush=True)
    total = high + 16_334_585 + 89_609_654 + 384_789_314
    assert cells == 66 and total <= 1144*2**20
    print("Margin ppm", (1-worst)*10**6//1, "high", high, "total", total, "spare", 1144*2**20-total)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main(replay.R.generate(verify=True))
