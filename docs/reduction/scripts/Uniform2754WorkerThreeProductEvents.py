"""Product one-row checks on every relative position and pair of direction words."""

from collections import Counter
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeProductSignals as B
from Uniform2754WorkerThreeProductScalar import shape_rate

MOD = 2049
BITS = list(product(range(2), repeat=4))


def trace(x, bits, target):
    y = used = 0
    occupied = int(x == y)
    events = ""
    for d, (b, c) in enumerate(zip(bits, target)):
        a, alt = (2 * x + b) % MOD, (2 * x + 1 - b) % MOD
        z, sib = (2 * y + c) % MOD, (2 * y + 1 - c) % MOD
        used += int(x != y and a in (z, sib))
        if x == y:
            event = "F" if b == c else "D"
        elif a == z:
            event = "E"
        elif a == sib:
            event = "V"
        else:
            event = "S" if alt == sib else "."
        events += event
        x, y = a, z
        occupied |= int(x == y) << (d + 1)
    return events, occupied, used


def runs():
    """Expected multiplicities for one fixed target word, before any rank tests."""
    table = Counter()
    for lo in range(5):
        for hi in range(lo, 5):
            n = (1 << lo) if hi == 4 else 1 << (3 + lo - hi)
            seq = ("." * (lo - 1) + "E" if lo else "") + "F" * (hi - lo)
            if hi < 4:
                seq += "D" + "." * (3 - hi)
            occupied = (1 << (hi + 1)) - (1 << lo)
            table[seq, occupied, int(lo > 0)] = n // 2 if lo else n
    for i in range(4):
        for flag in "VS":
            table["." * i + flag + "." * (3 - i), 0, int(flag == "V")] = 8
    table["....", 0, 0] = 16 * MOD - table.total()
    assert len(table) == 24
    return table


def directions():
    expected = runs()
    for target in BITS:
        actual = Counter(trace(x, bits, target) for x in range(MOD) for bits in BITS)
        assert actual == expected
    for seq, occ, increment in expected:
        arrivals = sum(c in "EVS" for c in seq)
        assert arrivals <= 1 and increment == arrivals - seq.count("S")
        assert occ == sum((c in "FD") << i for i, c in enumerate(seq)) + 16 * (
            seq[-1] in "FE"
        )
    # Two distinct labels can send on the same slot. A center stays throughout.
    parent = 1
    for bit in map(int, f"{1027:012b}"):
        parent = (2 * parent + bit) % MOD
    assert parent == 1025
    runs3 = [trace(0, BITS[0], BITS[0])] + [trace(parent, BITS[8], BITS[0])] * 2
    assert runs3 == [("FFFF", 31, 0), ("S...", 0, 0), ("S...", 0, 0)]
    print("Physical blocks", MOD * 16**2, "run types", len(expected))


def masks():
    for flags in range(32):
        v = int(flags & 17 == 17) * sum(
            (-1) ** m.bit_count() for m in range(0, 16, 2) if m & flags == 0
        )
        assert v == int(flags == 31)


def first():
    tests = 0
    for u in (16, 32, 64):
        for t in range(44):
            j, d = divmod(t, 4)
            first = {16: 3, 32: 2, 64: 1}[u]
            allowed = j > 1 or (j == 1 and d >= first)
            assert allowed == (u << t > 1024)
            if not allowed:
                continue
            # At any fixed activation slot the same source bound covers both alias parents.
            rate = shape_rate(u, j)[1] / 4096
            N = 1 << t
            cap = (u * N + MOD - 1) // MOD - N // MOD
            assert cap <= rate * (2 * (u - 1) * N)
            tests += 1
    print("Eligible first slots", tests)


def weights():
    rows = 0
    for N in (255, 1445, 2025):
        for F in range(N + 1):
            z = B.split(N, F)
            total = 0
            for b in range(12):
                z, x = divmod(z, B.BIN)
                lo = max(0, 4096 * F - (2048 * N >> b))
                hi = max(0, (4096 * N >> b) - 2048 * F)
                assert x == (min(lo, hi) if b else lo)
                total += x
            assert z == 0 and total == 2048 * F
            rows += 1
    print("Lane-zero rows", rows)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for the checks")
    directions()
    masks()
    first()
    weights()
