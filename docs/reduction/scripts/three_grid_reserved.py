"""Row 10 pilot with selected witness signs and scheduled returns."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from math import ceil, comb, factorial, perm
from pathlib import Path
import importlib.util
import subprocess
import sys
import tempfile

spec = importlib.util.spec_from_file_location('pairs', Path(__file__).with_name('three_grid_pairs.py'))
U = importlib.util.module_from_spec(spec)
spec.loader.exec_module(U)
S = U.S


def closing(tables, dormant=True, omit='', single=False, near=False, idle=Q(1), raw=False):
    roles = sum((U.roles(s, single, near) for s in range(3)), Counter())
    for first, cap in [(28, 15), (32, 12), (36, Q(28, 3))]:
        def price(v, weight):
            return Q(weight, 3 if v + 12 <= first else 1)
        assert sum(price(v, 2048 * U.prim(v)) for v in range(7, 28)) <= cap
        for release in range(1, 17):
            assert sum(price(v, 1 << max(0, 11 - (v-release)))
                       for v in range(release+9, 28)) <= cap

    @cache
    def full(k, a, b, c):
        total = 0
        for m, v in roles.items():
            for l in range(m + 1):
                if (omit == 'named B' and l) or (omit == 'named C' and m-l):
                    continue
                key = (k, a, b + l, c + m - l, 0)
                ways = comb(m, l) * factorial(a) * factorial(b + l) * factorial(c + m - l)
                total += v * ways * tables[l].get(key, 0)
        return ceil(S * total)

    @cache
    def value(k, a, b, c, g, h, u, x):
        # Optional cold labels, followed by mandatory ones already priced.
        if u:
            def old(i, j, t):
                return value(k, a + i, b + j, c + t, g, h, u - 1, x)
            active = 0
            if dormant and omit != 'old':
                if omit != 'old A':
                    active += 1581 * old(1, 0, 0)
                if omit != 'old B':
                    active += 1572 * old(0, 1, 0)
                if omit != 'old C':
                    active += 1564 * old(0, 0, 1)
            den = idle.numerator * 3 * 2**20
            return old(0, 0, 0) + (active * idle.denominator + den - 1) // den
        if x:
            def young(i, j, t):
                return value(k, a + i, b + j, c + t, g, h, 0, x - 1)
            if omit == 'young':
                return young(0, 0, 0)
            active = 2054 * young(1, 0, 0) + 1030 * (young(0, 1, 0) + young(0, 0, 1))
            return young(0, 0, 0) + (active + 2**20 - 1) // 2**20
        if (h and omit == 'recent') or (g and omit == 'latest'):
            return 0
        if h:
            def recent(i, j, t):
                return value(k, a + i, b + j, c + t, g, h - 1, 0, 0)
            return recent(1, 0, 0) + recent(0, 1, 0) + (recent(0, 0, 1) + 2) // 3
        if g:
            return value(k, a, b + 1, c, g - 1, 0, 0, 0) + value(k, a, b, c + 1, g - 1, 0, 0, 0)
        return full(k, a, b, c)

    if raw:
        return value
    return lambda k, h, g, u, x: value(k + 1, 0, 0, 0, g, h, u, x)


def step(d, mat, st):
    # w1..3 are resting cohorts, j0..2 due now or in the next two words.
    terms = Counter()
    for (e, l, u, w1, w2, w3, j0, j1, j2), v in st.items():
        for a in range(u + 1):
            terms[e, l, a + j0, u - a + w3, w1, w2, j1, j2] += v * comb(u, a)
    out = Counter()
    for (e, l, a, u, w1, w2, j1, j2), v in terms.items():
        for f, k, h, g, x in mat[e, l, a]:
            new = l + a - k - h - g
            w = (v * x + S - 1) // S
            if d < 16:
                out[f, k, u, new, w1, w2, j1, h + j2, g] += w
            else:
                for m, left, hold, z in U.sample(u, w1, w2, g):
                    out[f, k, left, new, z, hold, j1, h + j2] += (m * w + 363) // 364
    print(d, len(out), flush=True)
    return out


def finish(st, matrices, settle):
    out = Counter()
    for (e, l, u, y, z, hold, a, b), v in st.items():
        for j in range(u + 1):
            for f, k, h, g, x in matrices[20, False][e, l, a + j]:
                out[f, k, u - j + z, y, hold, b, h, g] += (v * x * comb(u, j) + S - 1) // S
    total = 0
    for (e, l, u, y, hold, b, h, g), v in out.items():
        for j in range(u + 1):
            for f, k, r, t, x in matrices[24, False][e, l, b + j]:
                assert not f
                w = (v * comb(u, j) * x + S - 1) // S
                total += w * settle(k, h + r, g + t, u - j + hold, y)
    return U.P.rows.weight(10, 0) * U.P.rows.unit_cap(0) * perm(14, 3) * Q(total, 2048**3 * S**2)


def run(matrices, tables, rates):
    for (d, _), matrix in matrices.items():
        exact = U.R.X.ranks(U.H.M.U.wordname(d), 1, 0)[8 if d == 24 else 0][1]
        assert sum(w for e, k, x, g, w in matrix[0, 1, 0] if not e and k == 1) == ceil(S * exact)
    if rates:
        for dormant in (True, False):
            settle = closing(tables, dormant)
            for pair in [(0, 0), (1, 0), (1, 1), (2, 2), (4, 4)]:
                ans = U.solve(False, matrices, settle, pair)
                print('old options', dormant, pair, float(ans), ceil(ans * 2**32), flush=True)
    else:
        st = Counter({(0, l, 14 - l, 0, 0, 0, 0, 0, 0): comb(14, l) * 15**(14-l) * S // 16**14
                      for l in range(1, 15)})
        for d in range(0, 20, 4):
            st = step(d, matrices[d, False], st)
        ans = finish(st, matrices, closing(tables))
        print('reserved', float(ans), ceil(ans * 2**32))


if __name__ == '__main__':
    assert sys.argv[1:] in ([], ['--rates'], ['--no-excess'])
    rates = '--rates' in sys.argv
    wide_cap = 2 if '--no-excess' in sys.argv else 4
    with tempfile.TemporaryDirectory() as tmp:
        exe = str(Path(tmp) / 'pairs')
        src = str(Path(U.__file__).with_suffix('.cpp'))
        subprocess.run(['c++', '-O3', '-std=c++17', '-isystem', '/opt/homebrew/include', '-L/opt/homebrew/lib',
                        src, '-lgmpxx', '-lgmp', '-o', exe], check=True)
        with U.P.M.processor(exe) as worker:
            matrices = {(d, False): U.mat(worker, d, False, True, True, d == 20 or not rates, wide_cap)
                        for d in range(0, 28, 4)}
    run(matrices, U.tables(), rates)
