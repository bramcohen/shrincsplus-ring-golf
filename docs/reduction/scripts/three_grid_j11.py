"""Width 16 at the aligned date 11, four lanes and ordinary witness prices."""
import argparse
from collections import Counter
from fractions import Fraction as Q
from functools import cache, partial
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


def tables(i):
    X, L = U.R.X, U.R.U.L
    half = partial(X.supply, slotter=partial(L.chosen, u=Q(1, 2)))
    H = i+5
    for b, table in X.tables(H, 16, half):
        if b == 16:
            suffix = table
    rows = half(H, 12)
    result = []
    for count in range(4):
        def build(n, b):
            return {k: {z: v for z, v in row.items() if z[2]-z[3] >= count}
                    for k, row in rows.items()}
        result.append(X.roll(H, 12, suffix, build))
    return result


def matrices(direct=False):
    with tempfile.TemporaryDirectory() as tmp:
        exe = str(Path(tmp)/'pairs')
        src = str(Path(U.__file__).with_suffix('.cpp'))
        subprocess.run(['c++', '-O3', '-std=c++17', '-isystem', '/opt/homebrew/include',
                        '-L/opt/homebrew/lib', src, '-lgmpxx', '-lgmp', '-o', exe], check=True)
        with U.P.M.processor(exe) as worker:
            return {d: U.mat(worker, d, False, True, True, direct=direct, cut=12)
                    for d in (0, 4, 8)}


def prefix(i, mats):
    n = i+4
    st = Counter()
    for l in range(1, n+1):
        start = Q(comb(n, l)*15**(n-l), 16**n)
        for e, k, _, g, v in mats[0][0, l, 0]:
            if e or g > 3 or 3-g > n-l:
                continue
            pay = Q(comb(n-l, 3-g), comb(n, 3))*U.prim(12)**(3-g)*Q(1, 2048)**g
            st[k, n-l-3+g, l-k-g] += ceil(start*pay*v)
    mid = Counter()
    for (l, u, x), v in st.items():
        for a in range(u+1):
            for e, k, h, g, w in mats[4][0, l, a]:
                mid[e, k, h, g, u-a, x] += (v*comb(u, a)*w+S-1)//S
    end = Counter()
    for (e, l, h, g, u, x), v in mid.items():
        for a in range(u+1):
            for b in range(x+1):
                m = v*comb(u, a)*comb(x, b)*2**b
                for f, k, r, z, w in mats[8][e, l, a+b]:
                    assert not f and not z
                    end[k+1, h, g+r, u-a, x-b] += (m*w+S-1)//S
    return end


def price(i, end, ts, mode=2, omit=''):
    roles = sum((U.roles(s, mode >= 1, mode >= 2) for s in range(3)), Counter())
    unused = U.prim(12) + sum(U.prim(v) for v in range(7, 12))/512

    @cache
    def full(k, a, b, c, d):
        total = 0
        for m, v in roles.items():
            for l in range(m+1):
                for y in range(m-l+1):
                    z = m-l-y
                    if (omit == 'named D' and z) or (omit == 'all D' and d+z):
                        continue
                    key = k, a, b+l, c+y, d+z
                    ways = comb(m, l)*comb(m-l, y)*factorial(a)*factorial(b+l)*factorial(c+y)*factorial(d+z)
                    total += v*Q(ways, 3**z)*ts[l].get(key, 0)
        return ceil(total*S)

    @cache
    def close(k, h, g, u, x, a=0, b=0, c=0, d=0):
        if h or g:
            def recent(p, q, r, s):
                return close(k, h-int(bool(h)), g-int(not h), u, x, a+p, b+q, c+r, d+s)
            val = recent(1, 0, 0, 0) if h else 0
            val += recent(0, 1, 0, 0)
            tail = recent(0, 0, 0, 1)
            if h:
                tail += recent(0, 0, 1, 0)
            else:
                val += recent(0, 0, 1, 0)
            return val + (tail+2)//3
        if u:
            def old(p, q, r, s):
                return close(k, 0, 0, u-1, x, a+p, b+q, c+r, d+s)
            active = old(1, 0, 0, 0)+old(0, 1, 0, 0)+old(0, 0, 1, 0)
            if omit != 'unused D':
                active += old(0, 0, 0, 1)
            return old(0, 0, 0, 0)+ceil(unused*active)
        if x:
            def young(p, q, r, s):
                return close(k, 0, 0, 0, x-1, a+p, b+q, c+r, d+s)
            active = 2054*young(1, 0, 0, 0)
            active += 1030*(young(0, 1, 0, 0)+young(0, 0, 1, 0)+young(0, 0, 0, 1))
            return young(0, 0, 0, 0)+(active+2**20-1)//2**20
        return full(k, a, b, c, d)

    val = sum(v*close(*key) for key, v in end.items())
    return U.P.rows.weight(i, 0)*U.P.rows.unit_cap(0)*perm(i+4, 3)*Q(val, S*S)


def report(i, mats, ts):
    assert 0 <= i <= 10
    end = prefix(i, mats)
    print(i, 'booking', U.P.rows.read_interior(U.P.rows.WORD[i], 11, 0)/2**32, flush=True)
    for mode, name in enumerate(('base', 'single', 'near')):
        amount = price(i, end, ts, mode)
        print(i, name, float(amount), ceil(amount*2**32), flush=True)
    for omit in ('unused D', 'named D', 'all D'):
        print(i, 'omit', omit, float(price(i, end, ts, omit=omit)), flush=True)


def directed():
    # Separate module instance for the historical degree-ten comparison.
    spec = importlib.util.spec_from_file_location('six', Path(__file__).with_name('three_grid_six.py'))
    six = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(six)
    R = six.R
    with tempfile.TemporaryDirectory() as tmp:
        exe, fw = str(Path(tmp)/'words'), str(Path(tmp)/'forward')
        R.P.M.compile_words(exe)
        R.compile_forward(fw)
        with R.P.M.processor(exe) as R.H.worker, R.P.M.processor(fw) as worker:
            R.init(worker, 10)
            base = R.prefix(11, 0, 10)
            for mode, name in enumerate(('historical', 'base', 'single', 'near')):
                if mode:
                    R.roles = lambda s, lag: U.roles(s, mode >= 2, mode >= 3)
                amount = sum(six.six(worker, 10, base, 11, s) for s in range(3))
                print('directed', name, float(amount), flush=True)


def first_use(indices):
    if not __debug__:
        raise SystemExit('Enable assertions for the first-use checks.')
    path = Path(__file__).with_name('Uniform2754WorkerThreeFirstUse.py')
    spec = importlib.util.spec_from_file_location('first_use', path)
    checker = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(checker)
    checker.check_caps()
    checker.check_sites()
    checker.replay(indices, checker.named())


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--directed', action='store_true', help='run the historical row 10 comparison')
    mode.add_argument('--first-use', action='store_true', help='report both conditional first-use prices in ticks')
    parser.add_argument('rows', nargs='*', type=int, metavar='ROW', help='rows 0 through 10 (default 10)')
    args = parser.parse_args()
    if any(i not in range(11) for i in args.rows):
        parser.error('rows must be between 0 and 10')
    if args.directed:
        if args.rows:
            parser.error('--directed takes no rows')
        directed()
    elif args.first_use:
        first_use(args.rows or [10])
    else:
        mats = matrices()
        for i in args.rows or [10]:
            report(i, mats, tables(i))
