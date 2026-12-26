"""Local arithmetic checks for slot order and the 2,752-byte output.

Run with Python 3.11+. Optionally pipe src/SignImage2752.lean on stdin
with --image to test the indicated ordinary RV64 pieces on synthetic
data. There are no system calls in the pieces, no keys and no oracle.
"""

import argparse
import re
import sys
from hashlib import sha256
from pathlib import Path
from struct import unpack

sys.path.insert(0, str(Path(__file__).resolve().parent))
from Uniform2754WorkerThreeBytes import B, N, T, CARRY, CUT, HEIGHT, SIZE, groups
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
            if vm:
                vm.reset()
                vm.x[10] = k
                vm.x[1] = 0x74AC
                for i, x in enumerate(xs):
                    vm.put(field(i), x, 24)
                vm.run(0x621C, 0x74AC)
                assert vm.x[10] == int(ok)
            if not ok:
                assert any(x >= n for x, n in zip(xs, limits, strict=True))
                bad += 1
                continue
            if vm:
                expected = [(field(i), w, r) for i, (w, r) in enumerate(layout)]
                assert vm.schedule == expected[::-1]
            # Compose the strips from the bottom up with separate strides,
            # independent of the downward Horner pass in the image.
            lo = hi = 0
            low_scale = high_scale = 1
            for (w, r), x in zip(layout, xs, strict=True):
                high, low = divmod(x, 1 << w)
                assert high < r
                lo += low_scale * low
                hi += high_scale * high
                low_scale *= 1 << w
                high_scale *= r
            assert lo < low_scale == 256**2549 and hi < high_scale <= 256**203
            if vm:
                assert vm.get(80, 2752) == lo + low_scale * hi
            good += 1
    print("pack probes", good, "in range", bad, "outside")


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--image", action="store_true", help="read SignImage2752.lean on stdin"
    )
    vm = Image(sys.stdin.read()) if parser.parse_args().image else None
    if vm:
        print("signer image digests match")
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
