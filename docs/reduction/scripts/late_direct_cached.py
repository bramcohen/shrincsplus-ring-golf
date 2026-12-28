"""Generate the contraction after caching the outgoing column products."""
from hashlib import sha256
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from late_direct_shared import S, replay, solve
from late_direct_timing import pack

HEADER = """import Init
namespace LateCached
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

structure Group where
  weights : Nat
  gains : Nat
  offset : Nat
  factor : Nat

def raw : List Group → Nat
  | [] => 0
  | g :: gs =>
    (((g.weights * g.gains) >>> (512 * g.offset)) % (2 ^ 512)) * g.factor + raw gs

def check (den unit tail target : Nat) (terms : List Group) : Bool :=
  let a := (raw terms + tail) * unit
  let c := (a + den - 1) / den
  decide ((c + 12 + unit - 1) / unit + 1 = target)
"""

CHECK = """import LateCachedData
set_option profiler true
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000
theorem LateCached.checked : LateCached.tests.all id = true := by decide +kernel
"""


def generate(deck, count=256):
    n, b, u = 18, 5, 16
    rows, q, pool = {}, {}, {}

    def visit(block, kind, key, value):
        if block == b and kind == 0:
            rows[key] = value
        if block == b + 1:
            (pool if kind else q)[key] = value

    list(solve(n, deck, [0] * 11, visit))
    rates = deck[S.index(u, b)]
    old, den = S.grid(u, b)
    word = 16 * rates.radix
    scale = den**n * 4 * word ** (n + 1)
    unit = 1 << (38 * n - 151)

    def factor(h, d):
        return den ** (n - d) * word ** (n - h - d)

    tests = []
    keys = sorted(rows)
    assert 0 < count <= len(keys)
    for r in range(count):
        key = keys[len(keys) * (2 * r + 1) // (2 * count)]
        i, age, h, x, y, z, t = key
        pairs = S.I.bands(den // 2048, old, n - h - x, age, y, z, t)
        tail = sum(
            w * factor(h, d) * sum(v * pool[o, s] for o, s, v in rates.pool.get((i, h, d), ()))
            for d, w in enumerate(S.I.pooled(den // 2048, old, n - h, n - h))
            if h + d > 10
        )
        terms = []
        raw = tail
        for d, weights in enumerate(S.I.triangle(pairs, 10 - h)):
            a = h + d
            p, yy, zz, tag = S.carry(n, b, age, x, y, z, t, a)
            gains = [
                sum(v * q[o, p, s, a - s, yy, zz, tag + j]
                    for o, s, j, v in rates.fine.get((i, h, e, d - e), ())) if w else 0
                for e, w in enumerate(weights)
            ]
            assert max(gains) * sum(weights) < 1 << 512
            raw += factor(h, d) * sum(v * w for v, w in zip(gains, weights, strict=True))
            terms.append(f"⟨{hex(pack(weights, 512))},{hex(pack(gains[::-1], 512))},"
                         f"{d},{hex(factor(h, d))}⟩")
        assert ((raw * unit + scale - 1) // scale + 12 + unit - 1) // unit + 1 == rows[key]
        tests.append(f"check {hex(scale)} {hex(unit)} {hex(tail)} {hex(rows[key])} ["
                     + ",".join(terms) + "]")
    return HEADER + "def tests : List Bool := [\n" + ",\n".join(tests) + "]\nend LateCached\n"


def write(deck, directory):
    for name, body in [("LateCachedData", generate(deck)), ("LateCachedCheck", CHECK)]:
        path = directory / (name + ".lean")
        path.write_bytes(body.encode())
        print(sha256(path.read_bytes()).hexdigest(), " " + path.name)


if __name__ == "__main__":
    write(replay.R.generate(verify=True), Path(sys.argv[1]))
