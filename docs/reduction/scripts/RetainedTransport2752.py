"""Check Board.TransportSpec on the packed rows, using the reference path maxima.

Run python3 -I -B docs/reduction/scripts/RetainedTransport2752.py at the repo root.
"""
from fractions import Fraction as Q
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from Uniform2754WorkerThreeEarlyPrices import transport


def prices(name):
    data = {}
    for line in Path(f"src/Uniform2752Retained{name.title()}.lean").read_text().splitlines():
        if m := re.match(rf"def {name}Row(\d+) ", line):
            e = int(m[1])
        elif m := re.match(r"  if j = (\d+) then \(if b then (0x\w+) else (0x\w+)\)", line):
            for b in (False, True):
                data[e, int(m[1]), b] = int(m[2 if b else 3], 16)
    return data


def first(b, n, g):
    if n <= 10 and g:
        if n == 10:
            return 10 if b else 22 + Q(26*31, 15)
        return (15 if b else 27) if n == 9 else 0
    if n < 10 or n >= 20:
        return 0
    if b:
        return (7, 4, 2)[n-10] if n <= 12 else 0
    direct = (13, 10, Q(7564, 1143), Q(1601, 381), Q(1708, 1143),
              Q(244, 381), Q(244, 1143))
    rho = 0 if n == 10 else Q(2**max(0, n-12) * (2**(20-n)-1), 511)
    return 26*rho + (direct[n-10] if n <= 16 else 0)


def check():
    donors, dated = prices("donor"), prices("dated")
    counts = [0, 0, 0]
    for line in Path("src/Uniform2752RetainedArithmetic.lean").read_text().splitlines():
        m = re.match(r"def a(\d+)_(\d+)_(\d) : Raw := ⟨(0x\w+), (0x\w+), (0x\w+), ", line)
        if not m:
            continue
        e, j, b = int(m[1]), int(m[2]), bool(int(m[3]))
        blocks, guards = int(m[4], 16), int(m[6], 16)
        a = donors[e, j, b]
        rows = [tuple((a >> (26*(10*t+i))) % 2**26 for i in range(10)) for t in range(36)]
        for s in range(6, 46):
            hits = (32*2**s+2048)//2049 - 2**s//2049
            basic = max(29, Q(29*2048*hits, 31*2**s))
            l = s//4
            n = s-j
            flags = [(7, False, Q((dated[e, j, b] >> (16*s)) % 65536, 32), 0)]
            if s < 44:
                flags.extend((2*i+1, False, (blocks >> (7*(4*l+i))) % 128, 1) for i in range(4))
            if s == 44:
                flags.extend((3+4*i, True, (guards >> (8*i)) % 256, 2) for i in range(2))
            for f, g, limit, which in flags:
                def row(t):
                    d = l - t//4
                    if (t < 0 or t >= 36 or t == j or
                            (t > j and 1 <= d <= 3 and not (f >> (d-1) & 1))):
                        return (0,)*10
                    return rows[t]

                cost = transport(g, tuple(row(s-r) for r in range(9, 20)))
                near = int(12 <= n <= (13 if b else 17))
                near += 3*int(g and 11 <= n <= (12 if b else 16))
                bill = basic + (3*e if g else e if s >= 11 else 0) + near
                bill += first(b, n, g) + Q(cost, 2**25)
                assert bill <= limit, (e, j, b, s, f, g, bill, limit)
                counts[which] += 1
    assert counts == [612*40, 612*38*4, 612*2], counts
    print("ordinary, arrival and guard checks", counts)


if __name__ == "__main__":
    check()
