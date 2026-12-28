"""Directed upper suffix calculation for degrees 5 through 29."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache, partial
from math import comb, inf, nextafter
from pathlib import Path
import importlib.util
import struct
import subprocess
import sys
import tempfile

spec = importlib.util.spec_from_file_location('stopping', Path(__file__).with_name('three_grid_stopping.py'))
L = importlib.util.module_from_spec(spec)
spec.loader.exec_module(L)
X = L.X
chosen = partial(L.chosen, u=Q(1, 2))
half = partial(X.supply, slotter=chosen)


def upper(v):
    assert v >= 0
    f = float(v)
    return nextafter(f, inf) if f < v else f


def compile_roll(exe):
    src = str(Path(__file__).with_suffix('.cpp'))
    subprocess.run(['c++', '-O3', '-std=c++17', '-frounding-math', '-ffp-contract=off',
                    src, '-o', exe], check=True)


def keys(H):
    for k in range(H+1):
        for a in range(H+1-k):
            for x in range(H+1-k-a):
                for y in range(H+1-k-a-x):
                    for z in range(H+1-k-a-x-y):
                        yield k, a, x, y, z


TERM = struct.Struct('=4id')


@cache
def ranks(H, name):
    groups = [bytearray() for _ in range(H+1)]
    for n in range(H+1):
        for k in range(n+1):
            for mask, rank in enumerate(X.ranks(name, k, n-k)):
                for i, v in enumerate(rank):
                    if v:
                        groups[i] += TERM.pack(k, n-k, mask, 0, upper(v))
    return groups


def roll(exe, H, b, T, named=0):
    assert 5 <= H <= 29 and b in range(4, 33, 4) and 0 <= named <= 3
    name = 'last' if b == 32 else 'second' if b == 4 else 'middle'
    head = ranks(H, name)
    tail = [bytearray() for _ in range(H+1)]
    for (i,A,B,C,D), v in T.items():
        assert min(i,A,B,C,D) >= 0 and i+A+B+C+D <= H
        tail[i] += TERM.pack(A,B,C,D,upper(v))
    data = bytearray(struct.pack('=ii', H, b))

    def append(group):
        data.extend(struct.pack('=I', len(group)//TERM.size))
        data.extend(group)

    # Supply is a sum of rank times mask weight. Keep these factors
    # separate instead of assembling millions of rational products.
    marks = bytearray()
    for n in range(H+1):
        for mask in range(16):
            for (m,e,r), v in X.marks(H, b, mask, n, chosen).items():
                assert n+m <= H and 0 <= e <= m and 0 <= r <= m
                if m-e >= named:
                    marks += TERM.pack(n,mask,m,30*e+r,upper(v))
    append(marks)
    for i in range(H+1):
        append(tail[i])
        append(head[i])
    raw = subprocess.run([exe], input=data, stdout=subprocess.PIPE, check=True).stdout
    assert len(raw) == 8*comb(H+5, 5)
    return {key: Q(v) for key, (v,) in zip(keys(H), struct.iter_unpack('=d', raw)) if v}


def terminal(H):
    return {(k,0,h,0,0): X.S.terminal(k,h) for k in range(H+1) for h in range(H-k+1)}


def verify(exe, H=5):
    T = approx_tail = terminal(H)
    worst = Q(0)
    for b in range(32, 3, -4):
        supply = half(H, b)
        for count in range(4):
            def build(n, t):
                return {i: {z: v for z, v in row.items() if z[2]-z[3] >= count}
                        for i, row in supply.items()}
            ref = X.roll(H, b, T, build)
            approx = roll(exe, H, b, approx_tail, count)
            for z in keys(H):
                exact = ref.get(z, 0)
                assert exact <= approx.get(z, 0) <= exact*(1+Q(1, 10**10))
                if exact:
                    worst = max(worst, approx[z]/exact-1)
            if count == 0:
                nxt, approx_nxt = ref, approx
        T, approx_tail = nxt, approx_nxt
    print('verified degree', H, 'max relative excess', float(worst), file=sys.stderr, flush=True)


def tables(exe, H, cut, named=0):
    T = terminal(H)
    for b in range(32, cut-1, -4):
        T = roll(exe, H, b, T, named if b == cut else 0)
        yield b, T


if __name__ == '__main__':
    H, cut = map(int, sys.argv[1:3])
    assert 5 <= H <= 29 and cut in range(4, 33, 4)
    with tempfile.TemporaryDirectory() as tmp:
        exe = str(Path(tmp)/'roll')
        compile_roll(exe)
        verify(exe)
        if '--check15' in sys.argv:
            verify(exe, 15)
        named = int(sys.argv[sys.argv.index('--named')+1]) if '--named' in sys.argv else 0
        for b, T in tables(exe, H, cut, named):
            if '--emit' in sys.argv:
                if b == cut:
                    X.emit(H, b, Counter(T))
            else:
                print(H, b, len(T), float(T.get((1,0,0,0,0), 0)), flush=True)
