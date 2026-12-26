"""Integer checks for the ring and owner prefix of the 2,752-byte verifier.

--images takes Alias29Images.lean and SignImage2752.lean on stdin,
concatenated in that order. Compare fixed slices only. No oracle calls.
"""

import argparse
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from Uniform2754WorkerThreeBytes import groups, legacy, word

CAPS = [7] * 4 + [6] * 4 + [8] * 24 + [7] * 12 + [11, 13]


# Re-encode the listed register operations for direct comparison with
# the inherited words. Branch distances here are in bytes at the old PCs.
def imm(d, a, n, f=0):
    return word(19, d, f, a, n % 4096)


def lui(d, base):
    return d * 128 + 55 + base


def shl(d, a, n):
    return imm(d, a, n, 1)


def shr(d, a, n):
    return imm(d, a, n, 5)


def add(d, a, b):
    return word(51, d, 0, a, b)


def sub(d, a, b):
    return word(51, d, 0, a, 1024 + b)


def bor(d, a, b):
    return word(51, d, 6, a, b)


def ld(d, a, p, f=3):
    return word(3, d, f, a, p)


def sd(b, a, p, f=3):
    return word(35, p % 32, f, a, b + 32 * (p // 32))


def branch(f, a, b, delta):
    assert -4096 <= delta < 4096 and delta % 4 == 0
    v = delta % 8192
    return word(
        99, (v & 30) + (v >> 11 & 1), f, a, b + 32 * ((v >> 5 & 63) + (v >> 12) * 64)
    )


def path_lane():
    return [shl(6, 6, 14), shl(29, 9, 26), add(29, 29, 6), imm(29, 29, 256)]


def serial(offset, byte):
    return [
        ld(6, 8, offset, 5),
        *path_lane(),
        ld(6, 8, byte, 4),
        shl(6, 6, 8),
        add(28, 29, 6),
    ]


def left_tail():
    return [
        sd(6, 10, 40),
        shr(6, 13, 1),
        shl(7, 14, 63),
        bor(6, 6, 7),
        sd(6, 10, 48),
        shr(6, 14, 1),
        shl(7, 15, 63),
        bor(6, 6, 7),
        sd(6, 10, 56),
        0x73,
    ]


def receive():
    return [
        ld(13, 12, 0),
        ld(14, 12, 8),
        ld(6, 12, 16),
        word(51, 6, 7, 6, 35),
        shl(14, 14, 7),
        shr(14, 14, 7),
        shl(7, 6, 57),
        bor(14, 14, 7),
        shr(15, 6, 7),
    ]


def unary():
    return [
        sd(28, 10, 8),
        sd(0, 10, 24),
        sd(0, 10, 32),
        shl(6, 13, 63),
        *left_tail(),
        *receive(),
    ]


def check_ring(verify):
    header = [
        lui(10, 4096),
        ld(6, 10, 224),
        shl(6, 6, 8),
        imm(6, 6, 231, 6),
        sd(6, 10, 0),
        sd(0, 10, 16),
        imm(11, 0, 64),
        imm(12, 10, 64),
        imm(5, 0, 0),
        ld(6, 10, 272),
        ld(7, 10, 264),
        imm(8, 10, 1088),
        imm(9, 0, 0),
        imm(23, 0, 1),
        shl(23, 23, 11),
        imm(23, 23, 1),
    ]
    count = verify(0x1F44, 0x1F84, header)
    walk = [
        imm(26, 7, 1, 7),
        shr(7, 7, 1),
        shl(6, 6, 1),
        add(6, 6, 26),
        imm(27, 6, 1, 4),
        branch(6, 27, 23, 8),
        sub(27, 27, 23),
        branch(6, 6, 23, 8),
        sub(6, 6, 23),
        sd(6, 8, 0, 1),
        sd(27, 8, 2, 1),
        sd(26, 8, 4, 0),
        add(27, 24, 9),
        ld(27, 27, 0, 4),
        sd(27, 8, 5, 0),
        add(27, 10, 9),
        ld(27, 27, 1024, 4),
        sd(27, 8, 6, 0),
        imm(9, 9, 1),
        imm(8, 8, 8),
        branch(6, 9, 25, -80),
    ]
    mark = [ld(13 + i, 19, 8 * i) for i in range(3)]
    guard = [
        imm(8, 8, -8),
        imm(9, 9, -1),
        imm(3, 0, 131),
        lui(19, 8192),
        *mark,
        imm(19, 19, 1472),
        ld(6, 8, 0, 5),
        *path_lane(),
        ld(6, 10, 1070, 4),
        imm(6, 6, 13),
        shl(6, 6, 8),
        add(28, 29, 6),
        imm(7, 0, 34),
        shl(7, 7, 8),
        add(24, 29, 7),
    ]
    count += verify(0x1F8C, 0x2034, [imm(25, 0, 46), *walk, *guard])
    count += verify(0x2038, 0x2058, serial(0, 5))
    pair = [
        shl(6, 16, 62),
        sd(6, 10, 24),
        shr(6, 16, 2),
        shl(7, 17, 62),
        bor(6, 6, 7),
        sd(6, 10, 32),
        shr(6, 17, 2),
        shl(7, 18, 62),
        bor(6, 6, 7),
        shl(7, 13, 63),
        bor(6, 6, 7),
        *left_tail(),
        *receive(),
    ]
    count += verify(0x205C, 0x20D4, pair)
    main = [
        imm(28, 28, -256),
        branch(1, 28, 24, 8),
        imm(3, 0, 135),
        *unary(),
        imm(3, 0, 131),
        branch(6, 29, 28, -108),
    ]
    stash = [imm(20 + i, 13 + i, 0) for i in range(3)]
    other = [*stash, *mark, *serial(2, 6), branch(0, 28, 29, 104)]
    rise = [imm(28, 28, -256), *unary(), branch(6, 29, 28, -96)]
    order = [
        ld(6, 8, 4, 4),
        *(imm(16 + i, 20 + i, 0) for i in range(3)),
        branch(1, 6, 0, 28),
        *(imm(16 + i, 13 + i, 0) for i in range(3)),
        *(imm(13 + i, 20 + i, 0) for i in range(3)),
        imm(19, 19, -32),
        imm(8, 8, -8),
        imm(9, 9, -1),
    ]
    count += verify(0x20D4, 0x221C, main + other + rise + order)
    count += verify(
        0x2220,
        0x2234,
        [lui(8, 4096), ld(11, 8, 224), ld(6, 8, 272), shl(6, 6, 48), bor(11, 11, 6)],
    )
    count += verify(0x2244, 0x225C, [imm(12 + i, 13 + i, 0) for i in range(6)])
    # Relocated parts have 4, 2, 1, 5, 1, 1 and 28 words.
    assert count + 4 + 2 + 1 + 5 + 1 + 1 + 28 == 231
    assert (len(walk), len(guard), len(main), len(other), len(rise), len(order)) == (
        21,
        20,
        28,
        15,
        25,
        14,
    )
    return count


def check_sign(source):
    old = source.split("\nnamespace Sign\n", 1)[1].split("\nend Sign", 1)[0]
    (literal,) = re.findall(r"^def code := unpack 32 3322 (0x[\da-fA-F]+)$", old, re.M)
    code = int(literal, 16).to_bytes(4 * 3322, "little")
    preserved = code[0x2ECC - 4096 : 0x31F0 - 4096]
    current = source.split("def code : List (BitVec 32) :=", 1)[1].split(
        "def payload :", 1
    )[0]
    compiled = b"".join(
        int(x, 16).to_bytes(4 * int(n), "little")
        for n, xs in re.findall(r"blocks 32 (\d+) \[([^\]]+)\]", current)
        for x in re.findall(r"0x[\da-fA-F]+", xs)
    )
    assert len(compiled) == 4 * 7964 and len(preserved) == 4 * 201
    assert compiled.count(preserved) == 1
    assert compiled[0x69CC - 4096 : 0x6CF0 - 4096] == preserved
    # Degree 35 seed and first step at 34. The conditional capture
    # stores at 0x3194..0x31b8 change neither x28 nor the radix in x3.
    expected = {
        0x2FB8: imm(27, 27, 256),
        0x2FFC: shl(4, 22, 14),
        0x3000: add(4, 4, 27),
        0x3014: lui(6, 8192),
        0x3018: imm(6, 6, 768),
        0x301C: add(28, 4, 6),
        0x3064: imm(3, 0, 135),
        0x3068: 0x12C0006F,
        0x3130: imm(28, 28, -256),
        0x3178: word(51, 6, 7, 6, 35),
        0x3190: imm(3, 0, 131),
        0x31B8: branch(6, 4, 28, -136),
    }
    for pc, v in expected.items():
        assert int.from_bytes(code[pc - 4096 : pc - 4092], "little") == v
    return len(preserved) // 4


def check_counts():
    for parent in range(2049):
        for bit in (0, 1):
            z = 2 * parent + bit
            mate = z ^ 1
            assert mate == z + 1 - 2 * bit
            assert z - 2049 * (z >= 2049) == z % 2049
            assert mate - 2049 * (mate >= 2049) == mate % 2049
            assert z % 2049 != mate % 2049
    assert len(CAPS) == 46 and sum(CAPS) == 352
    for g in range(23):
        main = sum(CAPS) + g
        other = 147 - g
        assert main + other + 45 == 544
        assert [e for e in reversed(range(13 + g)) if e == 34] == (
            [34] if g == 22 else []
        )
        cost = 44 + 46 * 19 + 45 * 44 + 1 + 29 * main + (g == 22) + 46 * 30 + 27 * other
        assert cost == 18456 + 2 * g + (g == 22)
        assert cost + 2 * 46 <= 18593
    for k in range(4):
        owner = groups(k)[0]
        d = len(owner)
        assert all(m > 0 and not m & (m - 1) for m in owner)
        assert d == 4 + k % 2 + k // 2
        for i in range(1 << d):
            c = 42 + 11
            for j in range(d):
                c += 24 + 8 + ((i >> j) & 1)
                if j < d - 1:
                    c += 6 + 30 + 3 + 1
            assert c == 72 * d + 13 + i.bit_count() <= 451


def main():
    if not __debug__:
        raise SystemExit("Run without -O so that checks are enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--images", action="store_true", help="read the two Lean listings on stdin"
    )
    args = parser.parse_args()
    check_counts()
    print("ring blocks 544, ordinary <= 18593")
    print("owner blocks 4..6, ordinary <= 451")
    if args.images:
        source = sys.stdin.read()
        (ro,) = re.findall(r"^def ro := unpack 8 1424 (0x[\da-fA-F]+)$", source, re.M)
        assert list(int(ro, 16).to_bytes(1424, "little")[712:758]) == CAPS
        print("inherited verifier words", check_ring(legacy(source)))
        print("copied signer words", check_sign(source))


if __name__ == "__main__":
    main()
