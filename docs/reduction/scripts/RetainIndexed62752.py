"""Generate exact radix pairs for block seven and check recovered digits."""
from functools import cache
from math import perm
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from Uniform2754WorkerThreeSixRank import raw, X
from Uniform2754WorkerThreeSixEntry import mask_rows


@cache
def weights(k, e, late, t):
    ne = 2 * (t & 3).bit_count()
    nl = 2 * (t >> 2).bit_count()
    a = [[0] * 16 for _ in (0, 1)]
    if e < ne or late < nl:
        return a
    pre = perm(e, ne) * perm(late, nl) * 2**(4-t.bit_count())
    for m, r, c, offers in raw(4)[1]:
        factor = pre * r * c**k
        for v, (lo, hi, prices) in enumerate(offers):
            z = factor * lo**(e-ne) * hi**(late-nl)
            for bit in range(4):
                if (t >> bit) & 1:
                    z *= prices[bit]
            a[v][m] += z
    for row in a:
        for b in (1, 2, 4, 8):
            for m in range(16):
                if not m & b:
                    row[m] -= row[m | b]
    return a


def encode(z):
    coeff = []
    assert z >= 0
    while z:
        z, x = divmod(z, X)
        coeff.append(x)
    n = sum(coeff)
    return n, sum(x * (n+1)**s for s, x in enumerate(coeff))


def sample(k, e, late, t, m):
    a = weights(k, e, late, t)
    out = []
    chk = [0] * (k+e+late+1)
    for v in (1, 0):
        n, z = encode(a[v][m])
        out.extend((n, z))
        for s in range(len(chk)):
            z, x = divmod(z, n+1)
            chk[s] += x * (1 if t else 4)
        assert z == 0
    assert chk == mask_rows(k, e, late, t)[m]
    return out


def emit(k, e, late):
    assert min(k, e, late) >= 0 and k+e+late <= 6
    points = set()
    if e+late <= 5:
        for m in range(1, 16):
            for d in range(4):
                if not m >> d & 1:
                    continue
                for i in (0, 1):
                    t = 2 * (m % (1 << d)) + i
                    if 2*(t & 3).bit_count() <= e and 2*(t >> 2).bit_count() <= late:
                        points.add((t, m))
    print("""import RetainIndexed2752
namespace RetainPacked2752.Projected.Indexed
set_option maxHeartbeats 30000000
set_option maxRecDepth 48000
""")
    name = f"b{k}{e}{late}"
    for t, m in sorted(points):
        n, z, u, y = sample(k, e, late, t, m)
        print(f"private theorem {name}_{t}_{m} : sample {k} {e} {late} {t} {m} = "
              f"(({n},{z}),({u},{y})) := by decide +kernel")
    print(f"\ndef {name} : Book {k} {e} {late} :=")
    print(f"  let b := empty {k} {e} {late}")
    for t, m in sorted(points):
        print(f"  let b := put b {t} {m} _ {name}_{t}_{m}")
    print("  b\n\nend RetainPacked2752.Projected.Indexed")


if __name__ == "__main__":
    emit(*map(int, sys.argv[1:]))
