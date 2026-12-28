"""Compare slot-dependent return vectors in the positive pilot sum."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from math import ceil, comb, perm
from pathlib import Path
import importlib.util
import subprocess
import sys
import tempfile

spec = importlib.util.spec_from_file_location('reserved', Path(__file__).with_name('three_grid_reserved.py'))
V = importlib.util.module_from_spec(spec)
spec.loader.exec_module(V)
U, S = V.U, V.S


def matrix(worker, d, direct, cut=28):
    r, den, data = U.atoms(d, False, True, True, d == cut-8, slots=True, direct=direct, cut=cut)
    n = 14 if d < cut-8 else 11
    print('slots', d, len(data), flush=True)
    # The multiplier selects four outputs by the word code 20.
    print(n, len(data), d+28-cut, file=worker.stdin)
    for row, counts in data:
        # Only the penultimate word needs all four outputs. At the
        # sampling and final words move the special count to column two.
        if d in (cut-12, cut-4):
            row = tuple(row[i + j] for i in range(0, 16, 4) for j in (0, 3, 2, 1))
        print(*row, *counts, file=worker.stdin)
    worker.stdin.flush()
    out = defaultdict(list)
    for line in worker.stdout:
        if line == 'end\n':
            return out
        j, l, a, b, c, k, h, g, num = map(int, line.split())
        q = r * den**(l + a + b + c)
        if d in (cut-12, cut-4):
            h, g = g, h
        out[j // 4, l, a + b + c, b, c].append((j % 4, k, h, g, (num * S + q - 1) // q))
    raise RuntimeError(worker.wait())


@cache
def terms(u, x, y):
    return [(a+b+c, b, c, u+x-a-b, y-c, comb(u, a)*comb(x, b)*comb(y, c))
            for a in range(u+1) for b in range(x+1) for c in range(y+1)]


def evolve(d, st, ordinary, slots, limit=2, drop=False, omit='', boundary=20, cut=28, labels=14):
    group = Counter()
    for (e, l, u, x, y, z, h, denied), v in st.items():
        for a, b, c, r, t, w in terms(u, x, y):
            if (b and 'X' in omit) or (c and 'Y' in omit):
                continue
            if b + c > limit:
                if drop:
                    continue
                w <<= b + c
                b = c = 0
            group[e, l, a, b, c, r, t, z, h, denied] += v * w
    out = Counter()
    for (e, l, a, b, c, u, x, y, h, denied), v in group.items():
        mat = slots[d][e, l, a, b, c] if b+c else ordinary[d][e, l, a]
        for f, k, r, g, w in mat:
            if boundary < cut-8 and d == cut-12 and g:
                continue
            val = (v * w + S - 1) // S
            if d == cut-4:
                assert not f
                out[k, h+r, denied+g, u, x] += val
            else:
                out[f, k, u, x, y, l+a-k-r-g, h+r, g] += val
    if d + 4 != boundary:
        return out
    result = Counter()
    denom = comb(labels,3)
    for (e, l, u, x, y, z, h, g), v in out.items():
        # At an earlier boundary all resting cohorts are eligible.
        for i in range(1 if boundary == cut-8 else min(3, z)+1):
            for m, u0, x0, y0 in U.sample(u, x, y, g+i):
                result[e, l, u0, x0, y0, z-i, h, 0] += (m * comb(z, i) * v + denom - 1) // denom
    return result


def run(ordinary, slots, tables, direct, pilot=False):
    def fold(**kw):
        st = Counter({(0, l, 14-l, 0, 0, 0, 0, 0): comb(14, l) * 15**(14-l) * S // 16**14
                      for l in range(1, 15)})
        for d in range(0, 28, 4):
            st = evolve(d, st, ordinary, slots, **kw)
        return st

    def report(name, st, close):
        total = sum(v * close(*z) for z, v in st.items())
        price = U.P.rows.weight(10, 0) * U.P.rows.unit_cap(0) * perm(14, 3) * Q(total, 2048**3 * S**2)
        print(name, float(price), ceil(price * 2**32), flush=True)
        return price

    settle = V.closing(tables)
    base = fold()
    single = report('single-site markers', base, V.closing(tables, single=True))
    if pilot:
        booking = U.P.rows.read_interior(U.P.rows.WORD[10], 27, 0)
        gap = ceil(single * 2**32) - booking
        print('booking', booking, 'gap', gap, 'ticks', gap / 2**32, 'microG')
        assert (booking, gap) == (9245999665, 6755334690)
        return
    high = report('slot vectors', base, settle)
    low = report('omit overflow', fold(drop=True), settle)
    scalar = report('uniform two', fold(limit=0), settle)
    assert low <= high <= scalar
    if not direct:
        for omit in ('X', 'Y', 'XY'):
            report('omit '+omit, fold(omit=omit), settle)
        for boundary in (12, 16):
            report('sample '+str(boundary), fold(boundary=boundary), settle)
        for omit in ('named B', 'named C', 'old A', 'old B', 'old C', 'old', 'young', 'recent', 'latest'):
            report('omit '+omit, base, V.closing(tables, omit=omit))


def build(direct, cut=28):
    with tempfile.TemporaryDirectory() as tmp:
        exe = str(Path(tmp) / 'pairs')
        src = str(Path(U.__file__).with_suffix('.cpp'))
        subprocess.run(['c++', '-O3', '-std=c++17', '-isystem', '/opt/homebrew/include', '-L/opt/homebrew/lib',
                        src, '-lgmpxx', '-lgmp', '-o', exe], check=True)
        with U.P.M.processor(exe) as worker:
            ordinary = {d: U.mat(worker, d, False, True, True, d == cut-8, direct=direct, cut=cut)
                        for d in range(0, cut, 4)}
        with subprocess.Popen([exe, '--slots'], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True) as worker:
            slots = {d: matrix(worker, d, direct, cut) for d in range(8, cut, 4)}
    return ordinary, slots


if __name__ == '__main__':
    assert sys.argv[1:] in ([], ['--direct'], ['--pilot'])
    direct = '--direct' in sys.argv
    ordinary, slots = build(direct)
    run(ordinary, slots, U.tables(), direct, pilot='--pilot' in sys.argv)
