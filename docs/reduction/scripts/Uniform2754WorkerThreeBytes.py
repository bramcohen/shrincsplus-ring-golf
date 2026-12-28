"""Integer checks for the 2,752-byte canonical-read argument.

Run with Python 3.11+. With --legacy, read src/Alias29Images.lean on
stdin to check the inherited parts of ringDigits and the top residue.
There are no hash queries, external packages or floating-point operations.
"""

import argparse
import re
import sys
from math import prod

B = 1 << 120
N = 131 * B
R = 1 << 104
T = 75723
CUT = (512, 960, 512, 312)
SIZE = (512, 992, 512, 412)
HEIGHT = (8, 9, 8, 8)
CARRY = (54398, 55563, 55713, 55304)
LEAF = ((101, 1263), (100, 1237), (100, 1233), (101, 1242))
TOP = (62, 190214365)


def ceildiv(x, y):
    return (x + y - 1) // y


def rectangles():
    assert 5713 == 29 * 197
    assert 5713 * T == 432605499 < 12896 * 33546 < 5713 * (T + 1)
    start = 0
    cells = 0
    for k, offset in enumerate((0, 223142400, 231329280, 310049280)):
        assert start == offset
        a, b = k % 2, k // 2
        w, h = ((960, 32)[a], (312, 100)[b])
        cells += w * h
        start += w * h * (745, 820, 820, 828)[k]
    assert start == 4992 * 2160 * 29 == 312698880
    assert cells == SIZE[1] * SIZE[3]
    return cells


def groups(k):
    # Keep the separate modulus-one edge at the start of HT1 and HT3.
    a, b = k % 2, k // 2
    return (
        [256] + [16] * (a + b) + [512, 512, 128],
        [16, 16, 32, 128, 128, 512, 512, 124],
        [1] + [16] * (1 - a) + [17, 32, 131, 256, 512, 512, 78],
        [8, 32, 32, 120, 128, 512, 512, 90],
        [1] + [16] * (2 - b) + [32, 56, 128, 256],
    )


def cursor(k):
    blocks = groups(k)
    height = len(blocks[0])
    short = (0, k % 2, 0, k // 2)
    assert height == 4 + sum(short)
    for i in range(1 << height):
        assert (i >> (height - 1)) < 2
    count = 0
    for l, edge in enumerate(blocks[1:]):
        s = short[l]
        parents = HEIGHT[l] - s
        assert parents > 1
        # The first parent uses field 140+l. Only HT3 ends at a parent.
        assert len(edge) == parents - 1 + (l < 3)
        for leaf in range(SIZE[l]):
            if (leaf >= CUT[l]) == s:
                i = leaf - s * (CUT[l] // 2)
                assert 0 <= i < 1 << (parents + 1)
                if l == 3 and s and leaf == SIZE[l] - 1:
                    assert leaf == 411 and i == 255 and parents == 7
                count += 1
    assert sum(map(len, blocks)) == 36
    return count


def path_radix(m):
    r = ceildiv(131 * ceildiv(B, m), R)
    # For 1 <= m <= 512, rounding B/m first crosses an integer
    # precisely at the two non-powers of two dividing 131 * 2^16.
    # Of those only 131 occurs on the four actual paths.
    assert 1 <= m <= 512 and r * R <= 1 << 128
    assert r == ceildiv(131 << 16, m) + (m in (131, 262))
    # The complete range of the padded input reaches the arithmetic
    # before the low-part range check. Bound it at both upper endpoints.
    if m & (m - 1):
        assert m * ((r * R - 1) // 131) + (m - 1) < 2 * B
        assert (m - 1) ** 3 + m - 1 < 1 << 64
    else:
        assert B % m == 0 and m * r * R == N
    return r


def check_fields(path):
    fixed = (
        [(92, 1), (121, 135)]
        + [(121, 131)] * 131
        + [(120, 262)]
        + [(0, r) for r in (8, 3, 8, 5, 5)]
        + [TOP]
        + list(LEAF)
    )
    assert len(fixed) == 144
    fields = fixed + [(104, path_radix(m)) for m in path]
    starts = [
        0,
        *(92 + 121 * i for i in range(133)),
        *([0] * 5),
        16184,
        16246,
        16347,
        16447,
        16547,
        *(16648 + 104 * i for i in range(36)),
    ]
    assert len(starts) == len(fields) == 180
    total = 0
    for i, ((w, r), p) in enumerate(zip(fields, starts, strict=True)):
        assert not w or p == total
        assert 1 <= r < 1 << 28
        assert r * (1 << 32) <= 1 << 64
        assert r << w <= 1 << (129 if 1 <= i <= 133 else 128)
        if i:
            assert w in (0, 62) or 100 <= w <= 121
            assert 80 + p // 64 * 8 + (24 if p % 64 else 16) <= 2832
        total += w
    high = prod(r for _, r in fields)
    assert total == 2549 * 8
    assert (256**203 - 1) // high == 1
    assert 256**202 < high < 256**203
    return high


def check_carries():
    for l, ((w, r), c) in enumerate(zip(LEAF, CARRY, strict=True)):
        limit = N >> (l in (1, 2))
        assert r == ceildiv(limit, c << w)
        assert (r << w) * c <= 1 << 128
    w, r = TOP
    assert r == ceildiv(N, (5 * T) << (19 + w))
    padded = ((r << w) * T * 5) << 19
    assert N < padded <= 1 << 128 and N % (1 << 19) == 0
    assert pow(2, 64, 5) == 1 and pow(2, 45, 5) == 2
    assert ((1 << 45) - 1) + 2 * 4 < 1 << 64


def legacy(source):
    block = source.split("\nnamespace Verify\n", 1)[1].split("\nend Verify", 1)[0]
    (literal,) = re.findall(
        r"^def code := unpack 32 1843 (0x[\da-fA-F]+)$", block, re.M
    )
    data = int(literal, 16)

    def verify(start, stop, expected):
        got = [(data >> (8 * (p - 4096))) & 0xFFFFFFFF for p in range(start, stop, 4)]
        assert len(got) == len(expected), (hex(start), len(got), len(expected))
        for j, (x, y) in enumerate(zip(got, expected, strict=True)):
            assert x == y, (hex(start + j * 4), hex(x), hex(y))
        return len(got)

    return verify


def word(op, d, f, a, b):
    return op | d << 7 | f << 12 | a << 15 | b << 20


def check_digits(verify):
    """Reassemble the six inherited slices in the public ringDigits block."""

    def put(b, a, p, f=3):
        return word(35, p % 32, f, a, b + (p // 32) * 32)

    def imm(d, a, n, f=0):
        return word(19, d, f, a, n % 4096)

    def shr(d, a, n):
        return imm(d, a, n, 5)

    def shl(d, a, n):
        return imm(d, a, n, 1)

    def mask(d, a, n):
        return imm(d, a, n, 7)

    def bor(d, a, b):
        return word(51, d, 6, a, b)

    def add(d, a, b):
        return word(51, d, 0, a, b)

    def qr(d, a, b=6):
        return [word(51, d, 7, a, b + 32), word(51, a, 5, a, b + 32)]

    def split(offset, guard=False):
        code = []
        for j, m in enumerate((15, 15, 31) if guard else (15, 15, 15, 15)):
            if j:
                code.append(shr(7, 7, 4))
            code.extend([mask(28, 7, m), put(28, 5, offset + j, 0)])
        return code

    def symbol(i, offset, delta=0, guard=False):
        return [shl(7, i, 1), add(7, 7, 17), word(3, 7, 5, 7, delta)] + split(
            offset, guard
        )

    # Position and height, owner bits, route and the upper limb / 5265.
    opening = [
        4096 + 128 * 5 + 55,
        imm(31, 5, 224),
        word(3, 14, 3, 5, 64),
        word(3, 15, 3, 5, 72),
        mask(7, 14, 511),
        put(7, 31, 8),
        put(16, 31, 16),
        put(13, 31, 24),
        put(12, 31, 32),
    ]
    for reg, shift in ((16, 9), (13, 19), (12, 28)):
        opening.extend([shl(28, reg, shift), bor(7, 7, 28)])
    opening.extend(
        [
            put(7, 31, 0),
            imm(7, 16, 960, 3),
            imm(28, 12, 312, 3),
            add(7, 7, 28),
            imm(28, 0, 6),
            word(51, 7, 0, 28, 1024 + 7),
            put(7, 31, 56),
            shr(28, 14, 29),
            imm(29, 0, -1),
            word(51, 29, 1, 29, 7),
            imm(29, 29, -1, 4),
            word(51, 28, 7, 28, 29),
            put(28, 31, 48),
            shr(6, 14, 35),
            shl(29, 15, 50),
            shr(29, 29, 21),
            bor(6, 6, 29),
        ]
    )
    for addr, m, s in ((80, 3, 43), (88, 1, 45)):
        opening.extend(
            [word(3, 29, 3, 5, addr), mask(29, 29, m), shl(29, 29, s), bor(6, 6, 29)]
        )
    opening.extend(
        [
            put(6, 31, 40),
            shr(15, 15, 14),
            4096 + 128 * 7 + 55,
            imm(7, 7, 1169),
            word(51, 15, 5, 15, 39),
        ]
    )
    words = verify(0x1538, 0x15EC, opening)
    top = [imm(6, 0, 255)] + qr(16, 15) + symbol(16, 1024)
    top += qr(16, 15) + symbol(16, 1028, 510) + [qr(16, 15)[0]]
    words += verify(0x15F0, 0x1678, top)
    guard = [imm(17, 17, -232)] + symbol(16, 1068, guard=True)
    guard += [
        word(3, 14, 3, 5, 80),
        shr(14, 14, 2),
        word(3, 15, 3, 5, 88),
        shr(15, 15, 1),
    ]
    words += verify(0x167C, 0x16BC, guard)
    # Form s + (255^6)t, change to two 48-bit limbs.
    rank = [
        qr(14, 14)[0],
        qr(15, 15)[0],
        word(51, 16, 3, 15, 38),
        word(51, 15, 0, 15, 38),
        add(14, 14, 15),
        word(51, 7, 3, 14, 15),
        add(16, 16, 7),
        shl(16, 16, 16),
        shr(7, 14, 48),
        bor(16, 16, 7),
        shl(14, 14, 16),
        shr(14, 14, 16),
    ]
    words += verify(0x16C8, 0x16F8, rank)
    assert 255**12 == 1445**6 * 2025**3 < 1 << 96
    assert (255**12 - 1) // 1445**5 < 1 << 48 and 1445 << 48 <= 1 << 64
    for start, stop, delta, radix, first, count in (
        (0x16FC, 0x18D4, 1020, 1445, 8, 6),
        (0x18D8, 0x19A0, -186, 2025, 32, 3),
    ):
        code = [imm(17, 17, delta), imm(6, 0, radix)]
        for j in range(count):
            if radix == 1445 and j < 5:
                code += qr(7, 16) + [shl(7, 7, 48), bor(14, 14, 7)]
            code += qr(15, 14) + symbol(15, 1024 + first + 4 * j)
        words += verify(start, stop, code)
    assert words + 7 == 282
    return words


def check_residue(verify):
    # Compare against an encoding of the calculation in the note.

    def rem(d, a):
        return word(51, d, 7, a, 32 + 17)

    expected = [
        word(19, 17, 0, 0, 5),
        word(3, 10, 3, 0, 32),
        word(3, 11, 3, 0, 40),
        rem(10, 10),
        rem(11, 11),
        word(51, 10, 0, 10, 11),
        word(19, 11, 5, 20, 19),
        rem(12, 21),
        word(19, 12, 1, 12, 1),
        word(51, 11, 0, 11, 12),
        rem(11, 11),
        word(19, 10, 0, 10, 5),
        word(51, 10, 0, 10, 32 * 32 + 11),
        rem(10, 10),
        word(19, 10, 1, 10, 19),
    ]
    return verify(0x2C4C, 0x2C88, expected)


def main():
    if not __debug__:
        raise SystemExit("Run without -O so that checks are enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--legacy", action="store_true", help="read Alias29Images.lean on stdin"
    )
    args = parser.parse_args()
    print("rectangle cells", rectangles())
    check_carries()
    paths = [sum(groups(k), []) for k in range(4)]
    assert all(sorted(p) == sorted(paths[0]) for p in paths)
    (product,) = {check_fields(p) for p in paths}
    print("common high product, leading 64 bits", product >> (1624 - 64))
    print("distinct moduli", len(set(paths[0])))
    print("profile, owner, HT0, HT1, HT2, HT3, leaf cases")
    for k in range(4):
        print(k, *map(len, groups(k)), cursor(k))
    if args.legacy:
        verify = legacy(sys.stdin.read())
        print("ring digit words", check_digits(verify))
        print("top residue words", check_residue(verify))


if __name__ == "__main__":
    main()
