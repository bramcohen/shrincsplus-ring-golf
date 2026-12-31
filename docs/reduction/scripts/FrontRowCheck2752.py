"""Recompute BinsPack.rowN independently of the sparse bin literals."""
from ast import literal_eval
from collections import defaultdict
from hashlib import sha256
from pathlib import Path
import re

SRC = Path(__file__).resolve().parents[3] / "src"
PREFIX = "Uniform2752InteriorBandSieve"
WIDTH = 288


def source(name):
    return (SRC / (PREFIX + name + ".lean")).read_text()


def aggregates():
    cells = defaultdict(dict)
    gaps = defaultdict(set)
    for z in range(7):
        text = source(f"AggData{z}")
        for e in range(3):
            for eta in range(3):
                assert f"| {e}, {eta} => d{e}{eta}" in text
                table = re.search(rf"^def d{e}{eta} .* := (.*)$", text, re.M)
                prev = 4386
                for t, value in literal_eval(table[1]):
                    assert 0 <= t < prev and 0 <= value < 2**50
                    prev = t
                    m, g = divmod(t, 129)
                    cells[m, eta, z + e * 7][g] = value
                    if value and (m, g) != (3, 0):
                        gaps[m, eta].add(g)
    return cells, gaps


def step(v):
    out = [0] * 129
    for d, x in enumerate(v):
        for s, n in ((16, 15), (8, 31), (4, 63)):
            out[min(128, d+s)] += n*x
    return out


def weights(v, g):
    return sum(v[g:]) + sum(v[g-l] << (WIDTH*l) for l in range(1, g+1))


def rows(i):
    expr = source(f"BinsData{i}").split("def rows : Rows :=")[1].split("theorem")[0]
    return literal_eval(expr.strip())


def observed(data):
    out = defaultdict(int)
    seen = set()
    for m, e, lows in data:
        assert 0 <= m < 34 and 0 <= e < 3 and (m, e) not in seen
        seen.add((m, e))
        prev = 129
        for low, pairs in lows:
            assert 0 <= low < prev and len(dict(pairs)) == len(pairs)
            prev = low
            for col, value in pairs:
                assert 0 <= col < 21 and 0 <= value < 2**WIDTH
                out[m, e, col] += value << (WIDTH*low)
    return out


def check():
    cells, gaps = aggregates()
    v = [1] + [0]*128
    digest = sha256()
    checked = nonzero = entries = keys = 0
    for i in range(34):
        assert sum(v) == 109**i
        w = [weights(v, g) for g in range(129)]
        data = rows(i)
        got = observed(data)
        n = sum(len(p) for _, _, ls in data for _, p in ls)
        if i == 4:
            print("i=4 keys, entries, live columns", len(data), n, sum(bool(x) for x in got.values()))
        entries += n
        keys += len(data)
        for m in range(34):
            for eta in range(3):
                mask = (1 << (WIDTH*(1+max(gaps[m, eta], default=-1)))) - 1
                for c in range(21):
                    want = 0
                    if i <= m and mask:
                        want = sum(x*w[g] for g, x in cells[m-i, eta, c].items() if g >= i) & mask
                    assert got[m, eta, c] == want, (i, m, eta, c)
                    digest.update(want.to_bytes(129*36, "little"))
                    checked += 1
                    nonzero += bool(want)
        v = step(v)
    print("keys, entries, columns, nonzero, fields", keys, entries, checked, nonzero, checked*129)
    print("word stream SHA256", digest.hexdigest())


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    check()
