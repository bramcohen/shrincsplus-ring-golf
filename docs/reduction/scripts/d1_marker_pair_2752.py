"""Replay whole forest coefficients from just the two endpoint prices."""
import hashlib
import sys
from collections import Counter, defaultdict
from functools import cache
from math import isqrt
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from AreaBlocksCost import gaps


def geometry():
    gap = gaps()
    keys = Counter()
    triples = 0
    for q in range(4, 29):
        for t in range(2, 29):
            for length in range(1, min(6, q - 1, gap(q, t+11)) + 1):
                h = min(35 - t, 10 - (length - 1).bit_length())
                g = gap(q, t+11+h)
                assert g < length << h
                key = length, h, g
                keys[key] = max(keys[key], q)
                triples += 1
    assert triples == 3888 and len(keys) == 179
    return keys


def price(i, e):
    z = (1 << i) - 1
    if e == 8:
        return z
    assert e == 4
    return 1 + isqrt((z << 16) - 1) if z else 0


def pack(length, h, g, cap, e):
    n = length << h
    k = 8 if e == 4 else 0
    size = (cap * ((g+h).bit_length() + 10 + k) + 7) // 8 + 1
    width = 8 * size
    row = (cap + 1) * width
    mask = (1 << (cap * row)) - 1
    fees = [price(i, e) for i in range(h)]
    arcs, last = defaultdict(list), defaultdict(list)
    for i in range(h):
        u = 1 << (h-i-1)
        for x in range((length << i) + 1):
            a, b = max(0, (2*x-1)*u), min(n, (2*x+1)*u)
            arcs[a].append((b, i))
            if b < n:
                last[max(0, a-g)].append(b)
    rows = {}
    steps = 0
    for y in range(n-g-1, -1, -1):
        if y and y % (1 << h) == 0:
            continue
        lo = max(g, y - 2*(y & -y)) + 1 if y else 0
        total = 0
        suffix = []
        for a in range(y+g, lo-1, -1):
            for b, i in arcs.get(a, ()):
                if b <= y:
                    continue
                child = 1 if b+g >= n else next(
                    (v for start, v in reversed(rows[b]) if start > y+g), 0)
                if child:
                    total += child + ((child * fees[i]) << width)
                    total &= mask
                    steps += 1
                    if y:
                        suffix.append((a, total << row))
        for b in last.get(y, ()):
            rows.pop(b, None)
        rows[y] = suffix
    return total << row, width, steps


def direct(length, h, g, cap, e):
    n = length << h
    arcs = [(max(0, (2*x-1)*u), min(n, (2*x+1)*u), price(i, e))
            for i in range(h) for u in [1 << (h-i-1)]
            for x in range((length << i) + 1)]

    @cache
    def visit(c, left, y, r):
        if not 0 <= r <= c:
            return 0
        if y+g >= n or not c:
            return int(y+g >= n and not c)
        return sum(visit(c-1, y+g, b, r) + f*visit(c-1, y+g, b, r-1)
                   for a, b, f in arcs if left < a <= y+g and y < b)

    word, w, _ = pack(length, h, g, cap, e)
    assert word == sum(visit(c, -1, 0, r) << ((c*(cap+1)+r)*w)
                       for c in range(cap+1) for r in range(c+1))
    visit.cache_clear()


def main():
    for length in range(1, 7):
        for h in range(1, 6):
            for g in range(min(length << h, 6)):
                for e in (4, 8):
                    direct(length, h, g, 6, e)
    digest = hashlib.sha256()
    steps = 0
    for (length, h, g), cap in sorted(geometry().items()):
        for e in (4, 8):
            word, width, additions = pack(length, h, g, cap, e)
            raw = word.to_bytes((word.bit_length()+7)//8, 'little')
            item = hashlib.sha256(raw).hexdigest()
            digest.update(f'{length} {h} {g} {cap} {e} {width} {item}\n'.encode())
            steps += additions
    assert steps == 5_927_004
    assert digest.hexdigest() == 'ef12e2d8be2fb26f88f7e06d921227d194f733670862798a211a2a463593251d'
    print(steps, digest.hexdigest())


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    main()
