"""Slot pilot through the untouched-idle rebate, before outer tracking."""
from collections import Counter
from fractions import Fraction as Q
from math import ceil, comb, perm
from pathlib import Path
import importlib.util

spec = importlib.util.spec_from_file_location('outer', Path(__file__).with_name('three_grid_outer.py'))
A = importlib.util.module_from_spec(spec)
spec.loader.exec_module(A)
V, U, S = A.V, A.U, A.S


def run(full, tables):
    def report(name, st, **kwargs):
        close = V.V.closing(tables, single=True, **kwargs)
        total = sum(v*close(*z) for z,v in st.items())
        price = U.P.rows.weight(10,0)*U.P.rows.unit_cap(0)*perm(14,3)*Q(total,2048**3*S**2)
        ticks = ceil(price*2**32)
        print(name, float(price), ticks, flush=True)
        return ticks

    raw = Counter()
    rebated = Counter()
    for l in range(1,15):
        key = (0,l,14-l,0,0,0,0,0)
        raw[key] = comb(14,l)*15**(14-l)*S//16**14
        rebated[key] = ceil(raw[key]*A.IDLE**(11-l))
    for d in range(0,28,4):
        raw = V.evolve(d,raw,*full)
        rebated = A.step(d,rebated,full)[0]
    single = report('single-site',raw)
    near = report('near',raw,near=True)
    idle = report('idle',rebated,near=True,idle=A.IDLE)
    booking = U.P.rows.read_interior(U.P.rows.WORD[10],27,0)
    print('booking',booking,'gap',idle-booking)
    assert single == 16001334355 and booking < idle < near < single


if __name__ == '__main__':
    run(V.build(False), U.tables())
