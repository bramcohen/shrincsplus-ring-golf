"""Price a common projected witness by checking it separately at each width."""
from functools import cache
from math import ceil
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).parent))
from size_balance_blocks_2752 import read
from Uniform2754WorkerThreeLateProjection import E, P, Q, envelope, factors

WIDTHS = (16, 32, 64)
ENDS = ((20, 24, 28), (22, 28), (22, 28), (22, 28)) + ((28,),) * 4
original = P.point


@cache
def shared(width, date, distance):
    return tuple(map(max, zip(*(original(w, date, distance) for w in WIDTHS))))


def rounded(v, precision=12):
    a = ceil(v * P.SCALE)
    shift = max(0, a.bit_length() - precision)
    x = ((a - 1) >> shift) + 1
    if x == 1 << precision:
        x >>= 1
        shift += 1
    assert 0 <= x < 1 << precision and shift < 256
    return x + (shift << 53), Q(x << shift, P.SCALE)


def fields(j, steps, precision=12):
    cells = 0
    for t, (e, r, word) in enumerate(steps):
        assert 0 <= e < 4096 and 0 <= r < 2**18
        rebuilt = 0
        for key in P.cases(j, t):
            offset = P.BITS * P.index(*key)
            a = (word >> offset) % 2**P.BITS
            x, shift, vertex = a % 2**53, (a >> 53) % 256, a >> 61
            assert x < 1 << precision and vertex < 32
            rebuilt |= (x + (shift << 53) + (vertex << 61)) << offset
            cells += 1
        assert word == rebuilt
    return cells


def run():
    weights = E.weights({(k, n) for k in range(3) for n in range(9, 29)})
    stages = cells = total = rows = 0
    for j, ends in enumerate(ENDS, 32):
        low = 10 if j < 35 else 9 if j == 35 else 11
        for m in ends:
            nums = factors(j, m)
            with patch.object(P, "point", shared), patch.object(P, "up", rounded):
                _, steps = P.plan(16, m, j, nums)
            stages += len(steps)
            cells += fields(j, steps)
            price = 0
            for w in WIDTHS:
                v, _ = P.plan(w, m, j, nums, steps)
                for n in range(low, m + 1):
                    leaf = min(1, Q(2*n, 2**min(11, 45-j)))
                    cap = P.opening(w, n, v)
                    price += ceil(weights[w, n] * 2 * leaf * envelope(j, n, nums)
                                  * Q(cap, 2**256 * 2048**n))
                    rows += 1
            total += price
            print(j, low, m, price, flush=True)
            low = m + 1
        assert low == 29
    assert rows == 447
    bits = stages * 30 + cells * 25
    print("rows stages cells bits ASCII", rows, stages, cells, bits, 5*((bits+31)//32))
    print("checks", stages*3, cells*3)
    print("projected", total, "increase", total-89609654)
    for d in (723140559, 688155870):
        bill = total + d + 384789314
        print("direct", d, "late", bill, "remaining", 1199570944-bill, 1326*2**20-bill)


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        path = Path(tmp)
        (path / "Uniform2754LateWeightedWalk.lean").write_text(read("Uniform2754LateWeightedWalk"))
        with patch.object(P, "SRC", path), patch.object(E, "data", lambda name: read(name[:-5])):
            run()
