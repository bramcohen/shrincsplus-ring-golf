"""Local arithmetic checks for slot order and the 2,752-byte output.

Run with Python 3.11+. Optionally pipe src/SignImage2752.lean on stdin
with --image to test the indicated ordinary RV64 pieces on synthetic
data. There are no system calls in the pieces, no keys and no oracle.
"""

import argparse
import json
import re
import sys
from hashlib import sha256
from pathlib import Path
from struct import unpack

sys.path.insert(0, str(Path(__file__).resolve().parent))
from Uniform2754WorkerThreeBytes import (
    B,
    N,
    T,
    CARRY,
    CUT,
    HEIGHT,
    SIZE,
    groups,
    check_digits,
    path_radix,
)
from Uniform2754WorkerThreeRingTrace import (
    bor,
    branch,
    imm,
    ld,
    lui,
    shl,
    shr,
    sub,
    word,
)
from Uniform2754WorkerThreeVerifierPrice import jump_to, records
from Uniform2754WorkerThreeUpperCuts import ROWS

STATE = 0x18D0
FIELDS = 0x70000
PATH_DATA = 0xFFB300
SAVED = 0x50000
ROM = 0xFF6000
MASK = (1 << 64) - 1
P = 255**6
D = 39 * 135 * 255**3


def field(i):
    return FIELDS + 24 * i


def little(x, n):
    return x.to_bytes(n, "little")


def nat(b):
    return int.from_bytes(b, "little")


def signed(x, n):
    return x - ((x >> (n - 1)) << n)


def literal(source, w):
    return b"".join(
        little(int(z, 16), w * int(n) // 8)
        for n, body in re.findall(r"blocks " + str(w) + r" (\d+) \[([^]]+)\]", source)
        for z in re.findall(r"0x[0-9a-fA-F]+", body)
    )


class Image:
    """Instruction reader with an optional pure one-block reply function."""

    def __init__(self, source):
        code = literal(source, 32)
        data = literal(source, 8)
        assert (
            sha256(code).hexdigest()
            == "e630c19ed85f6f5418311718c2673e8c75ec0f7f30905b6847806036c58da715"
        )
        assert (
            sha256(data).hexdigest()
            == "e7bd7fd10419f30a8eaf81206573ab6ff5a2d9e343ee070a1e657e538db42e6b"
        )
        self.ops = unpack("<7964I", code)
        self.mem = bytearray(1 << 24)
        assert len(data) == (1 << 24) - ROM
        self.mem[ROM:] = data
        self.reset()

    def reset(self):
        self.x = [0] * 32
        self.x[2] = STATE

    def get(self, p, n=8):
        return nat(self.mem[p : p + n])

    def put(self, p, x, n=8):
        assert 0 <= p <= ROM - n
        self.mem[p : p + n] = little(x, n)

    def run(self, pc, end, *, limit=65000, reply=None, trace=None):
        x = self.x
        self.divisors = []
        self.schedule = []
        stops = end if isinstance(end, tuple) else (end,)
        for _ in range(limit):
            if pc in stops:
                return pc
            if pc == 0x151C:
                self.divisors.append(x[12])
            if pc == 0x68E4:
                self.schedule.append((x[3], x[6], x[7]))
            assert pc % 4 == 0 and 4096 <= pc < 4096 + 4 * len(self.ops)
            w = self.ops[(pc - 4096) // 4]
            if trace is not None:
                trace(pc, w)
            op, d, f, z = w & 127, (w >> 7) & 31, (w >> 12) & 7, w >> 25
            a, b = x[(w >> 15) & 31], x[(w >> 20) & 31]
            imm = signed(w >> 20, 12)
            nxt = pc + 4
            if w == 0x73 and reply is not None:
                assert x[5] == 0 and x[11] == 64
                assert x[10] % 8 == x[12] % 8 == 0 and x[10] <= (1 << 24) - 64
                self.put(x[12], reply(self.get(x[10], 64)), 32)
                pc = nxt
                continue
            if op == 3:
                size = {3: 8, 4: 1, 5: 2, 6: 4}[f]
                p = (a + imm) & MASK
                assert p % size == 0 and p + size <= 1 << 24
                out = self.get(p, size)
            elif op == 35:
                p = (a + signed(d + (z << 5), 12)) & MASK
                size = 1 << f
                assert size <= 8 and p % size == 0
                self.put(p, b % (1 << (8 * size)), size)
                d = 0
            elif op == 55:
                out = signed(w & -4096, 32)
            elif op == 19:
                if f == 0:
                    out = a + imm
                elif f == 1:
                    out = a << (imm & 63)
                elif f == 3:
                    out = int(a < (imm & MASK))
                elif f == 4:
                    out = a ^ imm
                elif f == 5 and 0 <= imm < 64:
                    out = a >> (imm & 63)
                elif f == 5 and 1024 <= imm < 1088:
                    out = signed(a, 64) >> (imm & 63)
                elif f == 6:
                    out = a | imm
                elif f == 7:
                    out = a & imm
                else:
                    raise AssertionError(hex(w))
            elif op == 51:
                if z == 1:
                    if f == 0:
                        out = a * b
                    elif f == 3:
                        out = a * b >> 64
                    elif f == 5:
                        out = a // b
                    elif f == 7:
                        out = a % b
                    else:
                        raise AssertionError(hex(w))
                elif z == 32 and f == 0:
                    out = a - b
                elif z == 0:
                    if f == 0:
                        out = a + b
                    elif f == 1:
                        out = a << (b & 63)
                    elif f == 3:
                        out = int(a < b)
                    elif f == 4:
                        out = a ^ b
                    elif f == 5:
                        out = a >> (b & 63)
                    elif f == 6:
                        out = a | b
                    elif f == 7:
                        out = a & b
                    else:
                        raise AssertionError(hex(w))
                else:
                    raise AssertionError(hex(w))
            elif op == 99:
                if {
                    0: a == b,
                    1: a != b,
                    5: signed(a, 64) >= signed(b, 64),
                    6: a < b,
                    7: a >= b,
                }[f]:
                    nxt = jump_to(pc, w)
                d = 0
            elif op == 111:
                nxt = jump_to(pc, w)
                out = pc + 4
            elif op == 103 and f == 0:
                nxt = ((a + imm) & MASK) & ~1
                out = pc + 4
            else:
                raise AssertionError((hex(pc), hex(w)))
            if d:
                x[d] = out & MASK
            pc = nxt
        raise AssertionError("unfinished test")


def state_register(vm):
    assert vm.ops[:2] == (0x00002137, 0x8D010113)
    vm.reset()
    vm.x[2] = ROM
    vm.run(0x1000, 0x1008, limit=3)
    assert vm.x[2] == STATE
    vm.run(0x1008, 0x5808, limit=3)
    assert (vm.x[1], vm.x[2], vm.x[11]) == (0x1010, STATE, 0)

    writes, direct = [], []
    stores = branches = calls = indirect = 0
    for i, w in enumerate(vm.ops):
        pc = 0x1000 + 4 * i
        op = w & 127
        if op in (0x63, 0x6F):
            direct.append(jump_to(pc, w))
        if op == 0x23:
            stores += 1
        elif op == 0x63:
            branches += 1
        elif op == 0x73:
            assert w == 0x73
            calls += 1
        else:
            assert op in (0x03, 0x13, 0x33, 0x37, 0x67, 0x6F)
            indirect += op == 0x67
            if (w >> 7) & 31 == 2:
                writes.append(pc)
    assert (stores, branches, calls, indirect) == (1055, 906, 35, 51)
    assert writes == [0x1000, 0x1004]
    assert len(direct) == 1377
    assert all(0x1008 <= pc < 0x1000 + 4 * len(vm.ops) and pc % 4 == 0 for pc in direct)
    print("x2 writers", *map(hex, writes), "direct targets checked", len(direct))


def token(y):
    return (y // (1 << 19) // 5) % T


def top(y):
    return (y >> 19) // (5 * T)


def enc(y, m):
    assert 0 <= y < N
    if not m & (m - 1):
        return y // m
    return 131 * ((y % B) // m) + y // B


def split_records(k):
    return [(92, 1)] + [(w, r) for r, _, w, _ in records(k)]


def check_bounds():
    previous = 131 * (1 << 16)
    for m in range(1, 513):
        radix = path_radix(m)
        cap = 131 * ((B + m - 1) // m)
        assert enc(N - 1, m) < cap <= radix << 104 <= N and radix <= previous
        previous = radix
    # The untouched words of the partial fields must vanish on success.
    for k in range(4):
        layout = split_records(k)
        assert len(layout) == 180
        limits = [r << w for w, r in layout]
        assert all(w in (0, 62, 92, 100, 101, 104, 120, 121) for w, _ in layout)
        assert all(0 < r < 2**64 for _, r in layout)
        assert limits[0] == 2**92
        assert max(limits[134:139]) <= 2**64
        assert max(limits[139:]) <= 2**128
        assert top(N - 1) < limits[139]
        for l, c in enumerate(CARRY):
            bound = N // 2 if l in (1, 2) else N
            assert (bound - 1) // c < limits[140 + l]
        for m, n in zip(sum(groups(k), []), limits[144:], strict=True):
            assert enc(N - 1, m) < 131 * ((B + m - 1) // m) <= n


def inherited_words(vm):
    """Reassemble both routines at their absolute signer PCs."""
    checked = set()

    def compare(pc, expected):
        for i, v in enumerate(expected):
            p = pc + 4 * i
            assert p not in checked and vm.ops[(p - 4096) // 4] == v, (hex(p), hex(v))
            checked.add(p)
        return len(expected)

    compare(
        0x151C,
        [
            word(51, 13, 5, 11, 44),
            word(51, 5, 7, 11, 44),
            imm(6, 0, 0),
            imm(7, 0, 64),
            shl(5, 5, 1),
            shr(28, 10, 63),
            bor(5, 5, 28),
            shl(10, 10, 1),
            shl(6, 6, 1),
            branch(6, 5, 12, 12),
            sub(5, 5, 12),
            imm(6, 6, 1, 6),
            imm(7, 7, -1),
            branch(1, 7, 0, -36),
            imm(10, 6, 0),
            imm(11, 13, 0),
            imm(12, 5, 0),
            0x8067,
        ],
    )
    assert checked == set(range(0x151C, 0x1564, 4))
    checked.clear()

    def relocate(a, b, expected):
        assert len(expected) * 4 == b - a
        return compare(0x16DC + (a - 0x1538), expected)

    assert check_digits(relocate) == 275
    for pc, base in (
        (0x1790, 0xFFC000),
        (0x181C, 0xFFE000),
        (0x189C, 0xFFC000),
        (0x1A78, 0xFFD000),
    ):
        compare(pc, [lui(17, base)])
    compare(0x1860, [lui(6, 1 << 24), imm(6, 6, -912), ld(6, 6, 24)])
    compare(0x1B44, [0x8067])
    assert checked == set(range(0x16DC, 0x1B48, 4)) and vm.get(0xFFFC70 + 24) == P
    print("divide words", 18, "decoder words", len(checked))


def divisions(vm):
    """Check all quotient prefixes, including the final one before the return."""
    count = 0
    for m in sorted(set(range(1, 513)) | {*CARRY, 5 * T, (1 << 63) - 1}):
        for value in (0, m - 1, m, (m << 64) - 1, (1 << 127) + MASK, (1 << 128) - 1):
            high, low = divmod(value, 1 << 64)
            whole, rest = divmod(high, m)
            vm.x = [0] + [MASK - r for r in range(1, 32)]
            vm.x[1] = 0x1001
            vm.x[10:13] = [low, high, m]
            saved = vm.x.copy()
            steps = 0

            def check(pc, w):
                nonlocal steps
                if pc not in (0x152C, 0x1554):
                    return
                x = vm.x
                j = steps
                prefix = (rest << j) + (low >> (64 - j))
                assert (x[6], x[5]) == divmod(prefix, m) and x[6] < (1 << j)
                assert x[10] == (low << j) & MASK and x[7] == 64 - j
                assert x[12] == m and x[13] == whole
                steps += 1

            vm.run(0x151C, 0x1000, trace=check)
            assert steps == 65 and vm.divisors == [m]
            assert (vm.x[10] + (vm.x[11] << 64), vm.x[12]) == divmod(value, m)
            assert all(
                vm.x[r] == saved[r]
                for r in range(32)
                if r not in (5, 6, 7, 10, 11, 12, 13, 28)
            )
            count += 1
    print("divide probes", count, "prefix states", 65 * count)


def decoder(vm):
    """Exercise all indices separately in every alphabet lookup position."""
    radices = [255] * 3 + [1445] * 6 + [2025] * 3
    coverage = [set() for _ in radices]
    for i in range(2025):
        ks = [(i + 137 * j) % r for j, r in enumerate(radices)]
        for seen, z in zip(coverage, ks, strict=True):
            seen.add(z)
        v = i * D + 5265 * (ks[0] + 255 * (ks[1] + 255 * ks[2])) + i
        number = 0
        for z, r in reversed(list(zip(ks[3:], radices[3:], strict=True))):
            number = r * number + z
        z, w = divmod(number, P)
        w += P * (16772 if i & 1 else 0)
        z += P * (33545 if i & 2 else 0)
        assert v < D * 12896 and w < P * 16773 and z < P * 33546
        raw = (1 << 81) - 1 - i if i & 1 else (i**8) % (1 << 81)
        lf1 = 960 + i % 32 if i & 2 else i % 960
        lf2 = (17 * i) % 512
        lf3 = 312 + i % 100 if i & 4 else i % 312
        d = 4 + (lf1 >= 960) + (lf3 >= 312)
        loc = (raw % 512, lf1, lf2, lf3)
        p = sum(x << e for x, e in zip(loc, (0, 9, 19, 28), strict=True))
        vm.reset()
        vm.x[1] = 0x13F8
        vm.x[16], vm.x[13], vm.x[12] = lf1, lf2, lf3
        answer = raw % (1 << 64) + (((v << 14) + (raw >> 64 & 16383)) << 64)
        answer += (((w << 2) + (raw >> 78 & 3)) << 128) + (
            ((z << 1) + (raw >> 80)) << 192
        )
        vm.put(4160, answer, 32)
        vm.run(0x16DC, 0x13F8, limit=284)
        assert vm.x[2] == STATE and vm.get(4160, 32) == answer
        assert tuple(vm.get(4320 + 8 * j) for j in range(8)) == (
            p,
            *loc,
            raw >> 35,
            (raw >> 29) % (1 << d),
            d,
        )
        expected = []
        for j in (0, 1, *range(3, 12), 2):
            start = (0, 510, 7960, *([1020] * 6), *([3910] * 3))[j]
            symbol = vm.get(0xFFC000 + start + 2 * ks[j], 2)
            if j == 2:
                expected.extend([symbol & 15, (symbol >> 4) & 15, symbol >> 8])
            else:
                expected.extend((symbol >> (4 * b)) & 15 for b in range(4))
        assert list(vm.mem[5120:5167]) == expected and sum(expected) == 147
    assert all(seen == set(range(r)) for seen, r in zip(coverage, radices, strict=True))
    print("decoder probes", 2025, "distinct slot-index pairs", sum(radices))


def positions(vm):
    # First and last index of each rectangle, both sides of HT3's root.
    cells = [
        (0, 960, 312, 745),
        (223142400, 32, 312, 820),
        (231329280, 960, 100, 820),
        (310049280, 32, 100, 828),
    ]
    samples = 0
    for k, (offset, width, height, weight) in enumerate(cells):
        a, b = k % 2, k // 2
        for row in sorted({0, height - 1, min(255, height - 1), min(256, height - 1)}):
            for col in (0, width - 1):
                for upper in (False, True):
                    extra = weight - 1 if upper else 0
                    point = offset + weight * (row * width + col) + extra
                    v, x = divmod(point, 4992)
                    q, y = divmod(v, 2160)
                    q += 29 * 196 * upper
                    mark = (T - 1) * upper
                    hi, lo = divmod(q * T + mark, 33546)
                    raw = (
                        (511 if upper else 0)
                        | (511 << 9)
                        | (x % 128) << 18
                        | (y % 16) << 25
                        | ((1 << 52) - 1) << 29
                    )
                    V = (
                        hi * D
                        + x // 128
                        + 39 * (y // 16)
                        + 5265 * (255**3 - 1) * upper
                    )
                    W = P * (16773 if upper else 1) - 1
                    Z = lo * P + (P - 1) * upper
                    assert V < D * 12896 and W < P * 16773 and Z < P * 33546
                    c = 33546 * (V // D) + Z // P
                    assert c // T == q and c % T == mark and c < 5713 * T
                    assert point == raw // 2**18 % 128 + 128 * (V % 39) + 4992 * (
                        raw // 2**25 % 16 + 16 * (V // 39 % 135) + 2160 * (q % 29)
                    )
                    if vm:
                        vm.reset()
                        vm.put(4160, raw & MASK)
                        vm.put(4168, V << 14 | ((raw >> 64) & 16383))
                        vm.put(4176, W << 2 | ((raw >> 78) & 3))
                        vm.put(4184, Z << 1 | (raw >> 80))
                        vm.put(4104, (1 << 92) - 1, 16)
                        vm.run(0x1378, 0x1B48)
                        leaves = (raw % 512, col + 960 * a, 511, row + 312 * b)
                        assert tuple(vm.get(4328 + 8 * l) for l in range(4)) == leaves
                        assert vm.get(4320) == sum(
                            x << s for x, s in zip(leaves, (0, 9, 19, 28))
                        )
                        assert vm.get(4360) == raw >> 35
                        assert vm.get(4368) == (raw >> 29) % (1 << (4 + a + b))
                        assert vm.get(4376) == 4 + a + b
                        assert vm.get(STATE + 48) == k and vm.get(STATE + 56) == field(
                            180
                        )
                        assert vm.get(field(0), 16) == (1 << 92) - 1
                        assert sum(vm.mem[5120:5167]) == 147
                    samples += 1
    assert samples == 48
    print("position probes", samples)


def copy_top(vm):
    # Source slots use a stride different from the saved nodes.
    def src(j):
        return 0xC0000 + 72 * (823 - j)

    def dst(j):
        return SAVED + 32 * j

    def links(j, loc):
        return loc(2 * j) + (loc(2 * j + 1) << 32) if j < 412 else j % 5

    def value(j):
        return N - 1 - j * 1234567

    vm.reset()
    vm.x[17:19] = src(2), src(3)
    for j in range(2, 824):
        vm.put(src(j), value(j), 16)
        vm.put(src(j) + 16, links(j, src))
    vm.run(0x1018, 0x10EC)
    for j in range(2, 824):
        assert vm.get(dst(j), 16) == value(j)
        assert vm.get(dst(j) + 16) == links(j, dst)
    print("saved heap nodes", 822)


# Exclusive upper bounds and join moduli in ht3_image_2752.ROWS.
JOINS = (
    (
        (2, 124),
        (4, 512),
        (8, 512),
        (16, 128),
        (32, 128),
        (64, 32),
        (128, 16),
        (256, 16),
        (512, 1),
    ),
    (
        (2, 78),
        (4, 512),
        (8, 512),
        (16, 256),
        (32, 131),
        (64, 32),
        (128, 17),
        (248, 16),
        (992, 1),
    ),
    (
        (2, 90),
        (4, 512),
        (8, 512),
        (16, 128),
        (32, 120),
        (64, 32),
        (128, 32),
        (256, 8),
        (512, 1),
    ),
    (
        (2, 524288),
        (4, 256),
        (8, 128),
        (16, 56),
        (32, 32),
        (64, 16),
        (103, 16),
        (412, 1),
    ),
)


def heap_path(l, x, depth, local):
    j = (1 << depth) + local
    assert SIZE[l] <= j < 2 * SIZE[l]
    assert j == x + (1 << depth) - (CUT[l] // 2 if x >= CUT[l] else 0)
    steps = []
    while j > 1:
        j >>= 1
        steps.append(next(m for stop, m in JOINS[l] if j < stop))
    assert steps[0] == 1
    if l == 3:
        assert steps.pop() == 1 << 19
    return steps[1:]


def rom(vm):
    # Rows are read from root to leaf, independently of the packing order.
    g = groups(0)
    rows = [*g[1:4], g[4] + [0]] + [groups(k)[0] for k in (0, 1, 3)]
    for j, row in enumerate(rows):
        if vm:
            assert [
                vm.get(PATH_DATA + 32 * j + 2 * i, 2) for i in range(len(row))
            ] == row[::-1]
    return [row[::-1] for row in rows]


START = (0x1F88, 0x1E24, 0x1C9C, 0x1B48, 0x71A4, 0x725C, 0x7314)
END = (0x2054, 0x1F0C, 0x1D68, 0x1C78, 0x7240, 0x72F8, 0x73B0)


def walk(vm, rows, k, l, x):
    # The caller has visited higher layers and supplies their current cursor.
    owner = l == 4
    idx = (l + 1) % 5
    mods = groups(k)[idx]
    start = 144 + sum(map(len, groups(k)[:idx]))
    d = 4 + k % 2 + k // 2
    slot = d if owner else l
    short = 0 if owner else int(x >= CUT[l])
    depth = d if owner else HEIGHT[l] + 1 - short
    local = x if owner else x - short * (CUT[l] // 2)
    assert 0 <= local < 1 << depth
    if not owner:
        assert heap_path(l, x, depth, local) == mods
    sent = []
    divs = []
    if vm:
        vm.reset()
        vm.put(4368 if owner else 4328 + 8 * l, x)
        vm.put(STATE + 56, field(start + len(mods)))
        vm.x[17:19] = SAVED + 64, SAVED + 96
    for j in range(depth):
        bit = local >> (depth - 1 - j) & 1
        opposite = 1 - bit
        p = SAVED + 64 * (j + 1)
        tip = not owner and j == depth - 1
        limit = N // 2 if tip and l in (1, 2) else N

        def value(side):
            # Distinct states on both sides, including extreme high digits.
            return (
                limit - 1 - ((x * 257 + j * 73 + side * 37) % (1 << 19))
                if (x + j + side) % 3
                else (x + 2 * j + side)
            )

        y = value(opposite)
        if vm:
            for side in range(2):
                vm.put(p + 32 * side, value(side), 16)
                child = p + 64
                vm.put(
                    p + 32 * side + 16, side if tip else child + ((child + 32) << 32)
                )
        if l == 3 and j == 0:
            assert bit == int(x >= 256)
            if vm:
                vm.x[3] = SAVED
                vm.run(0x107C, 0x10EC)
                for side in range(2):
                    assert vm.get(4992 + 8 * side) == token(value(side))
                    assert vm.get(5008 + 16 * side, 16) == top(value(side))
                vm.x[17:19] = SAVED + 64, SAVED + 96
            expected_top = top(y)
        elif tip:
            divs.append(CARRY[l])
            leaf, carry = divmod(y, CARRY[l])
        else:
            m = rows[slot][j]
            if l in (1, 3) and j == depth - 2:
                assert m == (16 if short else 1)
                m = 1
            assert m == mods[len(mods) - 1 - len(sent)]
            divs.append(m)
            sent.append(enc(y, m))
    assert len(sent) == len(mods)
    for q, (r, _, w, _) in zip(
        reversed(sent), list(records(k))[start - 1 : start - 1 + len(sent)], strict=True
    ):
        assert 0 <= q < r << w
    if vm:
        vm.run(START[slot], END[slot])
        assert vm.divisors == divs and vm.x[17] == p + 32 * bit
        assert vm.x[22] == vm.get(STATE + 56) == field(start)
        assert [vm.get(field(start + j), 16) for j in range(len(mods))] == sent[::-1]
        if not owner:
            assert vm.get(field(140 + l), 16) == leaf
            assert vm.get(STATE + 32) == carry and vm.get(field(134 + l)) == bit
            if l == 3:
                assert vm.get(field(139), 16) == expected_top


def paths(vm):
    rows = rom(vm)
    total = 0
    for k in range(4):
        for l, size in enumerate(SIZE):
            for x in range(size):
                if (x >= CUT[l]) == (0, k % 2, 0, k // 2)[l]:
                    walk(vm, rows, k, l, x)
                    total += 1
        for x in range(1 << len(groups(k)[0])):
            walk(vm, rows, k, 4, x)
            total += 1
        print("profile", k, "order", *map(len, groups(k)))
    assert total == 7048
    print("path probes", total)


def reveal(vm):
    cuts = ((0x744C, 0x74A4), (0x2054, 0x20AC), (0x1F0C, 0x1F64), (0x1D68, 0x1E00))
    checks = 0
    for l, (plain, width, short, _) in enumerate(ROWS):
        widths = [width - (i < short) for i in range(plain + 9)]
        count = sum(widths)
        assert count == [1134, 946, 1134, 945][l]
        for x in (0, 255, 256, 311, 312, 411) if l == 3 else (0,):
            start = 0x830000 if l == 3 else 0x800000 + 0x10000 * l

            def label(j):
                return ((x * count + j) & 1) << 128 | (x * count + j + 1) * (
                    1 << 93
                ) + j + 1

            if vm:
                vm.reset()
                vm.put(4328 + 8 * l, x)
                for j in range(count):
                    y = label(j)
                    if l == 3:
                        vm.put(start + 16 * (x * count + j), y % (1 << 128), 16)
                        vm.put(0xE40000 + 4 * (x * count + j), y >> 128, 4)
                    else:
                        vm.put(start + 24 * j, y, 24)
            # Vary each column over its own range. The individual
            # tests do not require a constant-sum row.
            for d in range(width):
                off = 0
                expected = []
                for c, w in enumerate(widths):
                    digit = d % w
                    if vm:
                        vm.put(0x42000 + 8 * c, digit)
                    index = off + w - 1 - digit
                    assert off <= index < off + w
                    expected.append(label(index))
                    off += w
                if vm:
                    vm.run(*cuts[l])
                    dest = field((48, 69, 91, 112)[l])
                    assert [
                        vm.get(dest + 24 * c, 24) for c in range(len(widths))
                    ] == expected
                checks += len(expected)
    assert checks == 8890
    print("mark positions", checks)


def open_owner(vm):
    for bits in range(4):
        base, halves, quarters = 0x90000, 0x90200, 0x90400
        vm.reset()
        vm.x[22] = field(144)
        vm.x[17] = base
        for i in (0, 1):
            vm.put(5184 + 8 * i + 4, bits >> i & 1, 1)
            vm.put(base + 16 + 4 * i, halves + 64 * i, 4)
            vm.put(halves + 64 * i + 24, (i + 1) << 126, 24)
            for j in (0, 1):
                k = 2 * i + j
                vm.put(halves + 64 * i + 48 + 4 * j, quarters + 64 * k, 4)
                vm.put(quarters + 64 * k + 24, 2**128 + k + 1, 24)
                vm.put(quarters + 64 * k + 48, k, 4)
        vm.run(0x73B4, 0x744C)
        cur = 2 * (bits & 1) + (bits >> 1)
        assert vm.get(field(2), 24) == (2 - (bits & 1)) << 126
        assert vm.get(field(3), 24) == 2**128 + (cur ^ 1) + 1
        assert vm.get(field(138)) == cur
    print("owner openings", 4)


def check_export(vm, directory):
    """Match the assembler's named offsets with the checked Lean image."""
    manifest = json.loads((directory / "manifest.json").read_text())
    code = (directory / "code.bin").read_bytes()
    data = (directory / "data.bin").read_bytes()
    assert manifest["entry"] == 4096 and manifest["base"] == ROM
    assert len(code) == manifest["code"] and len(data) == manifest["data"]
    assert sha256(code).hexdigest() == manifest["code_sha256"]
    assert sha256(data).hexdigest() == manifest["data_sha256"]
    assert unpack("<7964I", code) == vm.ops and data == vm.mem[ROM:]
    expected = {
        "entry": 0x1000,
        "copy": 0x1028,
        "scan": 0x1238,
        "reject": 0x136C,
        "marked": 0x1378,
        "retry": 0x1450,
        "counts": 0x1460,
        "divide": 0x151C,
        "coordinates": 0x1564,
        "decode": 0x16DC,
        "attached": 0x1B48,
        "pack": 0x621C,
        "ring": 0x69CC,
        "row2": 0x6CF8,
        "menu": 0x6DA8,
        "chain": 0x7028,
        "opening": 0x73B4,
    }
    for name, start, pcs in (
        ("descend", 0, (0x1F9C, 0x1E48, 0x1CB0, 0x1B7C, 0x71B8, 0x7270, 0x7328)),
        ("end", 0, (0x2050, 0x1F08, 0x1D64, 0x1C74, 0x723C, 0x72F4, 0x73AC)),
        ("result", 0, (0x1F74, 0x1E10, 0x1C88)),
        ("reveal", 0, (0x7464, 0x206C, 0x1F24, 0x1D9C)),
        ("tree", 0, (0x3748, 0x41EC, 0x4D18, 0x5808)),
        ("offer", 0, (0x20EC, 0x2648, 0x2C10, 0x316C)),
        ("owner_tree", 4, (0x74C0, 0x7C28, 0x840C)),
    ):
        for index, pc in enumerate(pcs, start):
            expected[str((name, index))] = pc
    for name, pc in expected.items():
        assert manifest["labels"][name] == pc, name
    print("export matches, labels", len(expected))


def pack_run(vm, k, layout, xs, valid):
    """Start at the caller and compare the growing suffix at each carry test."""
    passed = 0
    if valid:
        # Independent little-endian strides. All high digits at indices
        # below i have combined radix strides[i].
        lo = hi = bits = 0
        radix = 1
        strides = []
        for (w, r), x in zip(layout, xs, strict=True):
            strides.append((bits, radix))
            high, low = divmod(x, 1 << w)
            assert 0 <= high < r
            lo += low << bits
            hi += high * radix
            bits += w
            radix *= r
        assert lo < 1 << bits and bits == 8 * 2549 and hi < radix <= 256**203

    if vm is None:
        return
    vm.reset()
    vm.put(STATE + 48, k)
    for i, x in enumerate(xs):
        vm.put(field(i), x, 24)
    before = vm.mem[field(0) : field(180)]

    def trace(pc, w):
        nonlocal passed
        if pc == 0x74AC:
            assert vm.x[10] == int(valid)
        elif pc == 0x69C4 and valid:
            i = 179 - passed
            b, h = strides[i]
            assert vm.x[3] == field(i) - 24 and vm.x[4] == 8 * 80 + b and vm.x[14] == 0
            assert vm.get(80, 2752) == (lo >> b) << b
            assert vm.get(0x72000, 26 * 8) == hi // h
            passed += 1

    stop = vm.run(0x74A4, (0x74BC, 0x1374), trace=trace)
    assert vm.x[5] == 1 and vm.x[10] == int(not valid)
    assert stop == (0x74BC if valid else 0x1374) and vm.ops[(stop - 4096) // 4] == 0x73
    assert vm.mem[field(0) : field(180)] == before
    if valid:
        assert passed == 180
        assert vm.get(80, 2752) == lo + (hi << bits)
        assert vm.schedule == [(field(i), *layout[i]) for i in reversed(range(180))]


def pack_checks(vm):
    good = bad = 0
    for k in range(4):
        layout = split_records(k)
        assert len(layout) == 180
        limits = [r << w for w, r in layout]
        bases = (0, 1, 132, 133, 134, 139, 140, 143, 144, 179)
        cases = [
            ([0] * 180, True),
            ([n - 1 for n in limits], True),
            (
                [(2 ** (i % 130) + 7919 * (i + 1)) % n for i, n in enumerate(limits)],
                True,
            ),
        ]
        for idx in bases:
            for value in (limits[idx], 1 << 191):
                xs = [0] * 180
                xs[idx] = value
                cases.append((xs, False))
        for xs, ok in cases:
            assert ok == all(x < n for x, n in zip(xs, limits, strict=True))
            pack_run(vm, k, layout, xs, ok)
            if ok:
                good += 1
            else:
                bad += 1
    if vm:
        print("suffix checks", 180 * good, "caller branches", good + bad)
    print("pack probes", good, "in range", bad, "outside")


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--image", action="store_true", help="read SignImage2752.lean on stdin"
    )
    parser.add_argument(
        "--export", type=Path, help="check generator output against --image"
    )
    args = parser.parse_args()
    if args.export and not args.image:
        parser.error("--export also needs --image")
    vm = Image(sys.stdin.read()) if args.image else None
    if args.export:
        check_export(vm, args.export)
    if vm:
        print("signer image digests match")
        state_register(vm)
        inherited_words(vm)
        divisions(vm)
        decoder(vm)
        copy_top(vm)
    check_bounds()
    positions(vm)
    paths(vm)
    reveal(vm)
    if vm:
        open_owner(vm)
    pack_checks(vm)


if __name__ == "__main__":
    main()
