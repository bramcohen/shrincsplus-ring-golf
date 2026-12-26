"""Check the 2,752-byte ring and owner prefix on synthetic field records.

Run with the exported verifier directory as the sole argument. The local
RV64 reader uses a deterministic synthetic table. No key or hash service.
"""

import argparse
import sys
from collections import Counter
from hashlib import sha256
from pathlib import Path
from struct import unpack, unpack_from

sys.path.insert(0, str(Path(__file__).resolve().parent))
from Uniform2754WorkerThreeBytes import N, groups
from Uniform2754WorkerThreeRingTrace import (
    CAPS,
    bor,
    branch,
    check_ring,
    imm,
    ld,
    lui,
    sd,
    shl,
    shr,
    word,
)
from Uniform2754WorkerThreeSignerSlots import Image, MASK

BASE = 0xFE6000
LO = (1 << 128) - 1


def check_listing(ops):
    """Compare the inherited operations with their relocated words."""
    starts = {
        0x1F44: 6512,
        0x1F8C: 6584,
        0x2038: 6756,
        0x205C: 6808,
        0x20D4: 6928,
        0x2220: 7260,
        0x2244: 7284,
    }
    checked = set()

    def compare(pc, expected):
        for i, w in enumerate(expected):
            p = pc + 4 * i
            assert p not in checked and ops[(p - 4096) // 4] == w, (p, hex(w))
            checked.add(p)
        return len(expected)

    def verify(a, b, expected):
        assert len(expected) * 4 == b - a
        return compare(starts[a], expected)

    assert check_ring(verify) == 189
    compare(6496, [lui(30, 0x3000), imm(30, 30, 0x120), ld(30, 30, 0), shl(30, 30, 32)])
    compare(6576, [lui(24, BASE + 8192), imm(24, 24, 8470 - 8192)])
    compare(6752, [111 + ((6928 - 6752) << 20)])
    compare(
        6788,
        [imm(6, 0, 1), imm(7, 28, 0), branch(1, 9, 6, 8), bor(7, 7, 30), sd(7, 10, 8)],
    )
    compare(7256, [branch(5, 9, 0, 6756 - 7256)])
    compare(7280, [imm(10, 0, 1280)])
    # Inline PathMerge. Just ten words after HASH, no JALR.
    merge = [
        lui(6, 4096),
        shl(7, 17, 1),
        bor(7, 7, 14),
        shl(7, 7, 40),
        bor(7, 7, 10),
        *(sd(b, 6, 8 * i) for i, b in enumerate((7, 11, 12, 13, 15, 16, 0, 0))),
        imm(10, 6, 0),
        imm(11, 0, 64),
        imm(12, 6, 64),
        imm(5, 0, 0),
        0x73,
        ld(10, 12, 0),
        ld(11, 12, 8),
        ld(6, 12, 16),
        imm(7, 0, 131),
        word(51, 6, 7, 6, 32 + 7),
        shl(11, 11, 8),
        shr(11, 11, 8),
        shl(6, 6, 56),
        bor(11, 11, 6),
        imm(12, 0, 0),
    ]
    assert len(merge) == 28
    compare(7308, merge)
    assert checked == set(range(6496, 7420, 4))
    compare(
        7420,
        [
            imm(20, 10, 0),
            imm(21, 11, 0),
            lui(5, 4096),
            ld(22, 5, 272),
            ld(25, 5, 280),
            imm(25, 25, -1),
            imm(26, 0, 1536),
            ld(27, 5, 224),
            imm(28, 0, 0),
            lui(24, 0x5000),
            imm(24, 24, 0),
        ],
    )
    compare(7768, merge)
    compare(
        7880,
        [
            imm(20, 10, 0),
            imm(21, 11, 0),
            imm(28, 28, 1),
            branch(6, 28, 25, 7464 - 7892),
        ],
    )
    print("relocated ring words", 231, "inline merges", 2)


class Verifier(Image):
    def __init__(self, directory):
        code = (directory / "code.bin").read_bytes()
        data = (directory / "data.bin").read_bytes()
        assert (
            sha256(code).hexdigest()
            == "2a6c653dbdee122cb6632f0d3e4c68ac95b03dfd5f2e44775206d1a4d996a728"
        )
        assert (
            sha256(data).hexdigest()
            == "19c04e8db81bc1599b4cae8de66ff0ca1ec84e05abb76f55d6435108d111fee4"
        )
        self.ops = unpack("<2124I", code)
        check_listing(self.ops)
        assert len(data) == (1 << 24) - BASE and list(data[8470:8516]) == CAPS
        self.mem = bytearray(BASE) + data

    def put(self, p, x, n=8):
        if self.running:
            assert any(
                a <= p and p + n <= b
                for a, b in ((4096, 4192), (4400, 4408), (5184, 5552))
            ), (p, n)
        super().put(p, x, n)


def digits(mem, t):
    # Read eleven four-digit symbols followed by the guard.
    cuts = []
    for base, count, times in (
        (0, 255, 1),
        (510, 255, 1),
        (1020, 1445, 6),
        (3910, 2025, 3),
    ):
        for j in range(times):
            index = (t * (1 + len(cuts)) + j * 49 + 13) % count
            n = unpack_from("<H", mem, BASE + base + 2 * index)[0]
            cuts.extend(n >> (4 * i) & 15 for i in range(4))
    n = unpack_from("<H", mem, BASE + 7960 + 2 * t)[0]
    cuts.extend((n & 15, n >> 4 & 15, n >> 8))
    assert len(cuts) == 47 and sum(cuts) == 147
    assert all(v <= c for v, c in zip(cuts, CAPS + [22], strict=True))
    return cuts


def reply(q):
    """Deliberately exercise high limbs and the two different projections."""
    assert 0 <= q < 1 << 512
    a = sum((j + 3) * ((q >> (64 * j)) & MASK) for j in range(8))
    top = 134 if q & 255 == 231 and (q >> 72) & 63 == 35 else 128 + a % 3
    return (a & MASK) + ((a * 37 & MASK) << 64) + (top << 128)


def project(a, e=120, rho=131):
    return a % (1 << e) + (((a >> 128) & MASK) % rho << e)


def fixture(vm, t, k, o):
    vm.running = False
    vm.x = [0] + [MASK - i for i in range(1, 32)]
    vm.mem[4096:0x5480] = b"\xa5" * (0x5480 - 4096)
    mods = groups(k)[0]
    d = len(mods)
    f0 = (19 * t + 17) % 512
    f1 = 960 + t % 32 if k % 2 else 959 - t % 960
    f2 = (37 * t) % 512
    f3 = 312 + t % 100 if k // 2 else 311 - t % 312
    p = f0 + (f1 << 9) + (f2 << 19) + (f3 << 28)
    route = (0, (1 << 46) - 1, (t**7) % (1 << 46), (0x155555555555 ^ t))[t % 4]
    assert p < 1 << 37 and route < 1 << 46 and o < 1 << d
    for i, val in enumerate((p, f0, f1, f2, f3, route, o, d)):
        vm.put(4320 + 8 * i, val)
    cuts = digits(vm.mem, t)
    vm.mem[5120:5167] = bytes(cuts)
    marks = []
    for i in range(47):
        radix = (135 if i == 0 else 131) << 121
        v = (
            radix - 1 - ((t * 103 + i * 79) << 58)
            if (i + t) % 2
            else ((1 << 119) + 31 * i + t)
        )
        marks.append(v)
        vm.put(8192 + 32 * i, v, 24)
    nonce = t % 5
    vm.put(0x3120, nonce)
    quotients = []
    for j, m in enumerate(mods):
        v = N // m - 1 if (j + t) % 2 else 0
        vm.put(0x5000 + 32 * j, v, 24)
        vm.put(0x5000 + 32 * j + 24, m)
        quotients.append(v)
    vm.running = True
    return p, route, marks, nonce, cuts, mods, quotients


def model(p, o, route, marks, nonce, cuts, mods, quotients):
    rows = []
    u = o
    subtracts = 0
    for j in range(46):
        bit = route >> j & 1
        z = 2 * u + bit
        u, v = z % 2049, (z ^ 1) % 2049
        subtracts += (z >= 2049) + ((z ^ 1) >= 2049)
        rows.append((u, v, bit))
    requests = []

    def ring(j, i, e, x, y=0, nu=0):
        s = ((e + 1) << 8) + (i << 14) + (j << 26) + (nu << 32)
        q = 231 + (p << 8) + (s << 64) + (y << 254) + (x << 383)
        requests.append(q)
        rho = 135 if j == 45 and e == 34 else 131
        return project(reply(q), 121, rho)

    g = cuts[-1]
    for j in range(45, -1, -1):
        u, v, bit = rows[j]
        if j == 45:
            x = marks[0]
            count = 13 + g
        else:
            count = CAPS[j]
            x = ring(j, u, count, left, right, nonce if j == 1 else 0)
        for e in reversed(range(count)):
            x = ring(j, u, e, x)
        y = marks[j + 1]
        for e in reversed(range(cuts[j])):
            y = ring(j, v, e, y)
        left, right = (y, x) if bit else (x, y)
    assert len(requests) == 544
    q = (
        1280
        + ((left >> 128) << 40)
        + ((right >> 128) << 41)
        + (p << 64)
        + (o << 112)
        + ((left & LO) << 128)
        + ((right & LO) << 256)
    )
    requests.append(q)
    x = project(reply(q))
    for j, (m, v) in enumerate(zip(mods, quotients, strict=True)):
        y = m * v + x % m
        i = o >> j
        left, right = (y, x) if i & 1 else (x, y)
        if j + 1 < len(mods):
            q = (
                1536
                + ((i >> 1) << 16)
                + (j << 28)
                + (p << 64)
                + (left << 128)
                + (right << 256)
            )
            requests.append(q)
            x = project(reply(q))
    requests.append(
        4 + ((p % 512) << 12) + ((p >> 9) << 64) + (left << 128) + (right << 256)
    )
    assert len(requests) == 545 + len(mods)
    cycles = 18456 + 2 * g + (g == 22) + subtracts - 6 * route.bit_count()
    return rows, requests, cycles


def run(vm, t, k, o):
    args = fixture(vm, t, k, o)
    p, route, marks, nonce, cuts, mods, quotients = args
    rows, requests, cycles = model(p, o, route, marks, nonce, cuts, mods, quotients)
    seen = 0
    costs = [0, 0, 0]
    calls = Counter()
    d = len(mods)
    link = vm.x[1]

    def ask(q):
        nonlocal seen
        assert vm.x[10:13] == [4096, 64, 4160] and q == requests[seen], (t, k, o, seen)
        seen += 1
        return reply(q)

    def visit(pc, w):
        if w == 0x73:
            calls[pc] += 1
        else:
            cost = 4 if w & 127 == 51 and w >> 25 == 1 else 1
            costs[(pc >= 7260) + (pc >= 8176)] += cost

    vm.run(6496, 7260, reply=ask, trace=visit)
    assert seen == 544 and vm.x[9] == MASK and vm.x[30] == nonce << 32
    assert vm.x[19] == 8192 and vm.x[8] == 5176
    for j, (u, v, bit) in enumerate(rows):
        offset = 5184 + 8 * j
        assert unpack_from("<HHBBBB", vm.mem, offset) == (
            u,
            v,
            bit,
            CAPS[j],
            cuts[j],
            0xA5,
        )
    vm.run(7260, 7420, reply=ask, trace=visit)
    assert seen == 545 and vm.x[1] == link and vm.x[12] == 0
    assert vm.x[10] + (vm.x[11] << 64) == project(reply(requests[544]))
    vm.run(7420, 8176, reply=ask, trace=visit)
    assert seen == 544 + d and vm.x[1] == link and vm.x[24] == 0x5000 + 32 * d
    assert vm.x[22] == o >> (d - 1) and vm.x[28] == d - 1
    vm.run(8176, 8284, reply=ask, trace=visit)
    assert vm.get(4400) == 0x5000 + 32 * d and seen == len(requests)
    assert costs == [cycles, 72 * d + 13 + o.bit_count(), 26], (t, costs)
    assert calls == Counter(
        {
            6888: 45,
            6992: 352 + cuts[-1],
            7156: 147 - cuts[-1],
            7376: 1,
            7836: d - 1,
            8280: 1,
        }
    )
    return seen, cuts[-1]


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "directory", type=Path, help="Directory containing code.bin and data.bin"
    )
    vm = Verifier(parser.parse_args().directory)
    owners = [(k, o) for k in range(4) for o in range(1 << len(groups(k)[0]))]
    assert len(owners) == 144
    counts = Counter()
    total = 0
    for t in range(255):
        n, g = run(vm, t, *owners[t % len(owners)])
        counts[g] += 1
        total += n
    assert set(counts) == set(range(23))
    print(
        "guard indices",
        sum(counts.values()),
        "guard digits",
        len(counts),
        "wide",
        counts[22],
    )
    print("owner cases", len(owners), "synthetic requests including first draws", total)


if __name__ == "__main__":
    main()
