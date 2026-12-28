"""Check the three short terminal rate families against exact rates."""

from collections import Counter
from functools import cache
from itertools import product
from math import comb, perm, prod
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from late_direct_blocks import replay


@cache
def histogram():
    text = (Path(__file__).resolve().parents[3] / "src" / "Alias29Alphabet.lean").read_text()
    packed = int(re.search(r"def last : Nat := (0x[0-9a-f]+)", text)[1], 16)
    return Counter(tuple((packed >> (16*j+4*i)) & 15 for i in range(4)) for j in range(2025))


@cache
def count(key):
    return sum(mass for row, mass in histogram().items() if all(x < y for x, y in zip(row, key)))


def atom(c, t, weight):
    def span(s):
        def below(end):
            return count(tuple(x if s <= j < end else 8 for j, x in enumerate(t)))
        return (sum(2**(3-j+s)*below(j) for j in range(s, c+1) if t[j] == 8),
                2**(s+3-c)*below(4))

    slots = []
    for j in range(3):
        if j > c:
            slots.append((0, 0))
            continue
        a, b = span(j+1)
        local = count(tuple(x if h == j else 8 for h, x in enumerate(t)))
        slots.append((a+32400*(t[j] == 8)+32*local, b))
    words = [weight, *[v for pair in [span(0), *slots] for v in pair]]
    assert all(0 <= x < 2**20 for x in words)
    return sum(x << (20*j) for j, x in enumerate(words))


@cache
def table(c, mask, neg):
    mass = Counter()
    for row, weight in histogram().items():
        for t in product(*[(x, 8) if j <= c else (8,) for j, x in enumerate(row)]):
            mass[t] += weight
    rows = []
    need = mask | (1 << c)
    for t, weight in sorted(mass.items()):
        seen = sum((x < 8) << j for j, x in enumerate(t))
        if seen & need == need and (need ^ seen).bit_count() % 2 == neg:
            rows.append(atom(c, t, weight))
    return rows


def cost(c, m, neg, e, l, R, T):
    a, b = 2*(m & 3).bit_count(), 2*(m >> 2)
    if e < a or l < b:
        return 0
    factor = (16 if m else 64)*129600**m.bit_count()*perm(e, a)*perm(l, b)
    value = 0
    for q in table(c, m >> 1, neg):
        word = lambda j: (q >> (20*j)) % 2**20
        x, y, z, w = [word(j)+R*word(j+1) for j in (1, 3, 5, 7)]
        asked = prod(32400+v for j, v in enumerate((y, z, w)) if m & (1 << j))
        value += word(0)*(y+z)**(e-a)*w**(l-b)*asked*sum((T*x)**k for k in range(9-e-l))
    return factor*value


@cache
def pair(c, i, o, e, l, neg):
    masks = [m for m in range(i, 2 << c, 2) if bool(m) == o]
    def batch(R, T):
        return sum(cost(c, m, neg, e, l, R, T) for m in masks)
    X = batch(1, 1)+1
    return X, batch(X, X**9)


def digit(c, i, o, k, e, l, s):
    def read(neg):
        X, Z = pair(c, i, o, e, l, neg)
        return Z // X**(9*k+s) % X
    return max(0, read(False)-read(True))


def check(deck):
    for c in range(3):
        checked = 0
        for d in range(9):
            for i, k in product(range(2), range(9-d)):
                pool = Counter()
                for e in range(d+1):
                    raw = {}
                    if k < 4:
                        raw = {(o, s): v for o, s, v in deck[6+c].fine.get((i, k, e, d-e), ())}
                    for o, s in product(range(2), range(k+d+1)):
                        v = digit(c, i, o, k, e, d-e, s)
                        if k < 4:
                            assert v == raw.get((o, s), 0), (c, i, o, k, e, d-e, s)
                            checked += 1
                        pool[s] += comb(d, e)*v
                want = Counter()
                for _, s, v in deck[6+c].pool.get((i, k, d), ()):
                    want[s] += v
                assert pool == want, (c, i, k, d)
                checked += k+d+1
        sizes = [len(table(c, m, t)) for m in range(1 << c) for t in range(2)]
        print(c, sizes, checked, max(x.bit_length() for x in
              (pair(c, i, o, e, d-e, t)[0] for d in range(9) for e in range(d+1)
               for i, o, t in product(range(2), repeat=3))), flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check(replay.R.generate(verify=True))
