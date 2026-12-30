"""Exact check of FirstCover.Tariff.Board.TransportSpec e j b
(src/Uniform2752LargeFirstReadTransportSpec.lean) for the nine endpoints e, j < 36 and
supported 1 j b: 612 triples, 194 inequalities each (118,728).

The Lean definitions are transliterated (wireBill: basicPrice, exitPrice, nearReserve,
rootRate, wireCost = Uniform2752InteriorBandTransport.transport over wireRows). The tables
(dated, donor, rates e j b) are parsed from the Lean sources in src/. Nothing is imported
from other scripts. The maxima over path rows and lag rows are taken over the entrywise
maximal rows of each table, which leaves them unchanged since all prices are nonnegative.
Comparisons are exact (Fraction).

Run from the checkout root: python3 -I -B docs/reduction/scripts/RetainedTransportCheck2752.py
See docs/reduction/RetainedTransportCheck2752.md.
"""
import re, sys
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
import numpy as np


def src(m):
    return Path('src', m + '.lean').read_text()


def num(t):
    t = t.strip()
    return int(t, 16) if t.startswith('0x') else int(t)


def parse_chain(text, name):
    i = text.index(f'def {name} ')
    body = text[i:].split(':=', 1)[1]
    end = re.search(r'\n(def |theorem |-- End|end |\n)', body)
    body = body[:end.start()] if end else body
    table = {}
    for m in re.finditer(r'if j = (\d+) then (\(if b then (\S+) else (\S+?)\)|(\S+)) else', body):
        table[int(m.group(1))] = (m.group(3), m.group(4)) if m.group(3) else (m.group(5), m.group(5))
    tail = re.split(r'\belse\s*\n', body)[-1].strip()
    m = re.fullmatch(r'\(if b then (\S+) else (\S+?)\)', tail)
    default = (m.group(1), m.group(2)) if m else (tail, tail)
    return lambda j, b: table.get(j, default)[0 if b else 1]


ENDS = (1, 2, 3, 4, 5, 8, 13, 20, 33)
dsrc = src('Uniform2752RetainedDated')
DROW = {e: parse_chain(dsrc, f'datedRow{e}') for e in ENDS}
def dated(e, j, b, s): return (num(DROW[e](j, b)) >> (16 * s)) % 65536
osrc = src('Uniform2752RetainedDonor')
OROW = {e: parse_chain(osrc, f'donorRow{e}') for e in ENDS}
def donor(e, j, b, s, i): return (num(OROW[e](j, b)) >> (26 * (10 * s + i))) % 2**26

asrc = src('Uniform2752RetainedArithmetic')
RAW = {}
for m in re.finditer(r'^def (a\d+_\d+_[01]) : Raw := ⟨(0x[0-9a-f]+|\d+), (0x[0-9a-f]+|\d+), (0x[0-9a-f]+|\d+),', asrc, re.M):
    RAW[m.group(1)] = (int(m.group(2), 0), int(m.group(3), 0), int(m.group(4), 0))
RCH = {e: parse_chain(asrc, f'rates{e}') for e in ENDS}
def read(x, w, i): return (x >> (i * w)) & (2**w - 1)
def block(e, j, b, z, g): return read(RAW[RCH[e](j, b)][0], 7, 4 * z + g)
def arrive(e, j, b, i, s): return 32 * block(e, j, b, s // 4, i)      # Tariff.arrive i s
def guardP(e, j, b, up): return read(RAW[RCH[e](j, b)][2], 8, 1 if up else 0)

# Retained.Local
def hits(u, n): return (u * n + 2048) // 2049 - n // 2049
def basicPrice(u, q, s):
    return max(F(q), F(q * 2048 * hits(u, 2**s), (u - 1) * 2**s))
def exitPrice(u, e, s, g):
    if g: return 3 * e
    if 11 <= s: return e + (2 if (u == 16 and s <= 14) else 0)
    return 0
def nearReserve(b, j, g, s):
    r = F(1) if (j + 12 <= s <= j + (13 if b else 17)) else F(0)
    if g and j + 11 <= s <= j + (12 if b else 16): r += 3
    return r

# rates
def rho(n): return F(0) if n == 10 else F(2**max(0, n - 12) * (2**max(0, 20 - n) - 1), 511)
def interiorRate(g, n):
    if n <= 10: return F(31, 15) if (g and n == 10) else F(0)
    return rho(n)
DIRECT = {10: F(13), 11: F(10), 12: F(7564, 1143), 13: F(1601, 381), 14: F(1708, 1143), 15: F(244, 381), 16: F(244, 1143)}
TRIPLE = {10: F(7), 11: F(4), 12: F(2)}
def directRate(b, g, n):
    if g and n <= 10:
        if n == 10: return F(10 if b else 22)
        return F(15 if b else 27) if n == 9 else F(0)
    return TRIPLE.get(n, F(0)) if b else DIRECT.get(n, F(0))
def rootRate(b, j, g, s):
    n = max(0, s - j)
    return directRate(True, g, n) if b else 26 * interiorRate(g, n) + directRate(False, g, n)

# Uniform2752InteriorBandTransport
def hit(d, x, z): return (z - 2**d * (1024 + x)) % 2049 < 2**d
def kind(i, x): return 7 - i if (x == 0 or x == 2**i) else min(7, 8 - i)
def entry(n, z, i, x):
    d = max(0, n - (i + 2))
    return 2**max(0, 11 - d) - 1 if (x <= 2**i and 1 <= d <= 10 and hit(d, x, z)) else 0
@lru_cache(None)
def coeff(n, z):
    acc = [0] * 8
    for i in range(8):
        for x in range(2**i + 1):
            acc[kind(i, x)] += entry(n, z, i, x)
    return tuple(acc)
def colB(h, z, b): return (z + 512 * b + 6147 - (3 * 2**(8 + h) if b < 2**h else 0)) % 2049
def alt9(z): return (z + 1665) % 2049
def pathRow(guard, z, code, alt):
    r = list(coeff(9, alt9(z) if alt else z)) if guard else []
    for h in range(4): r += list(coeff(10 + h, colB(h, z, code % 2**(h + 1))))
    return tuple(r)
def residues(guard): return [512 + i for i in range(1537)] if guard else [1024 + i for i in range(513)]
def paths(guard):
    return [pathRow(guard, z, code, alt) for z in residues(guard) for code in range(16)
            for alt in ((False, True) if guard else (False,))]
def lagRows(n): return [coeff(n, c) for c in range(2049)]

def maximal(rows):
    """Entrywise-maximal rows of a table (duplicates removed)."""
    A = np.array(sorted(set(rows), key=lambda r: -sum(r)), dtype=np.int64)
    keep = []
    for r in A:
        if keep and np.any(np.all(np.array(keep) >= r, axis=1)): continue
        keep.append(r)
    return np.array(keep, dtype=np.int64)

TABLES = {}
def table(name):
    if name not in TABLES:
        TABLES[name] = maximal(paths(name[1]) if name[0] == 'paths' else lagRows(name[1]))
    return TABLES[name]

def maxdot(T, a):
    a = np.array(a[:T.shape[1]] + [0] * max(0, T.shape[1] - len(a)), dtype=np.int64)
    assert int(T.max()) * (2**26) * T.shape[1] < 2**62
    return int((T @ a).max()) if len(T) else 0

def getD(xs, i, d): return xs[i] if i < len(xs) else d
def sel(r): return r[2:]
def early(guard, rows):
    r0, r1, r2 = getD(rows, 0, []), getD(rows, 1, []), getD(rows, 2, [])
    v = (3 * getD(r0, 0, 0) + 7 * getD(r0, 1, 0)) if guard else 0
    return v + getD(r1, 0, 0) + 3 * getD(r1, 1, 0) + getD(r2, 1, 0)
def jointPrices(guard, rows):
    out = sel(getD(rows, 0, [])) if guard else []
    for h in range(4): out += sel(getD(rows, h + 1, []))
    return out
def transport(guard, rows):
    t = early(guard, rows) + maxdot(table(('paths', guard)), jointPrices(guard, rows))
    for k in range(6): t += maxdot(table(('lag', 14 + k)), sel(getD(rows, 5 + k, [])))
    return t

# TransportRows
def included(j, n, f, s):
    if not s <= 35: return False
    if j < s and s // 4 < n and n - s // 4 <= 3:
        return (f >> (n - s // 4 - 1)) % 2 == 1
    return True
def wireActive(j, t, l, f, n): return n <= t and t - n != j and included(j, l, f, t - n)
def wireRows(e, j, b, t, l, f):
    return [[donor(e, j, b, t - n, i) if wireActive(j, t, l, f, n) else 0 for i in range(10)]
            for n in (9 + i for i in range(11))]
def wireCost(e, j, b, t, l, f, g): return transport(g, wireRows(e, j, b, t, l, f))
def wireBill(e, j, b, s, l, f, g):
    return (basicPrice(32, 29, s) + exitPrice(32, e, s, g) + nearReserve(b, j, g, s)
            + rootRate(b, j, g, s) + F(wireCost(e, j, b, s, l, f, g), 2**25))

if __name__ == '__main__':
    assert len(RAW) == 612
    n = fails = 0
    eq = {'ordinary': 0, 'arrival': 0, 'guard': 0}
    pos = {}
    for e in ENDS:
        for j in range(36):
            for b in (False, True):
                if b and j < 4: continue
                items = [('ordinary', wireBill(e, j, b, s, s // 4, 7, False), F(dated(e, j, b, s), 32), (e, j, b, s))
                         for s in range(6, 46)]
                items += [('arrival', wireBill(e, j, b, s, s // 4, 2 * i + 1, False), F(arrive(e, j, b, i, s), 32),
                           (e, j, b, s, i)) for s in range(6, 44) for i in range(4)]
                items += [('guard', wireBill(e, j, b, 44, 11, 7 if up else 3, True), F(guardP(e, j, b, up)),
                           (e, j, b, up)) for up in (False, True)]
                for k, L, R, at in items:
                    n += 1
                    if L > R:
                        fails += 1
                        print('FAIL', k, *at)
                    elif L == R:
                        eq[k] += 1
                    elif k not in pos or R / L - 1 < pos[k][0]:
                        pos[k] = (R / L - 1, at)
    for k in ('ordinary', 'arrival', 'guard'):
        print(k, 'equalities', eq[k], 'least positive room', f'{float(pos[k][0]):.4e}', 'at', *pos[k][1])
    print('transport checks', n, 'fails', fails)
    print('equalities', sum(eq.values()), 'least positive room',
          ' '.join(f'{k} {float(pos[k][0]):.4e}' for k in ('ordinary', 'arrival', 'guard')))
