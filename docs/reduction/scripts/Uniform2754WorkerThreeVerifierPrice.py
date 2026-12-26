"""Integer bounds on the 2,752-byte RV64 verifier. Python 3.11+.

Optionally check the static control paths against the published image.
This counts instructions and call sites. It does not evaluate any hash.
"""

import argparse
import sys
from hashlib import sha256
from pathlib import Path
from struct import unpack as struct_unpack, unpack_from

sys.path.insert(0, str(Path(__file__).resolve().parent))
from Uniform2754WorkerThreeRingTrace import (
    check_counts,
    imm,
    ld,
    sd,
    shl,
    shr,
    branch,
    sub,
    add,
    lui,
    bor,
    word,
)
from Uniform2754WorkerThreeBytes import CUT, HEIGHT, SIZE, LEAF, TOP, groups, path_radix
from Uniform2754WorkerThreeUpperCuts import ROWS, cap


def records(k):
    for i in range(1, 134):
        yield (
            135 if i == 1 else 262 if i == 133 else 131,
            92 + 121 * (i - 1),
            120 if i == 133 else 121,
            0,
        )
    for r in (8, 3, 8, 5, 5):
        yield (r, 0, 0, 0)
    yield (TOP[1], 16184, TOP[0], 0)
    for (w, r), p in zip(LEAF, (16246, 16347, 16447, 16547), strict=True):
        yield (r, p, w, 0)
    for j, m in enumerate(sum(groups(k), [])):
        yield (path_radix(m), 16648 + 104 * j, 104, m)


def unpack(k):
    x = 2**1624 - 1
    limbs = 51
    total = 1042 + 3
    work = 0
    chunks = [0] * 4
    single = []
    for i, (r, p, w, _) in enumerate(records(k)):
        chunks[i // 45] += limbs
        if limbs == 1:
            single.append(i + 1)
        assert 1 < r < 2**32
        work += limbs
        x //= r
        total += (
            8 + 15 * limbs + 10 + 8 * (p % 64 != 0) + {0: 12, 62: 16}.get(w, 17) + 1
        )
        if limbs > 1 and x < 1 << (32 * (limbs - 1)):
            limbs -= 1
        assert x < 1 << (32 * limbs)
    assert x == limbs == 1
    assert chunks == [2089, 1644, 1198, 541 - k % 2 - 3 * (k // 2)]
    assert sum(chunks) == work and single == [178, 179]
    # At most 50 decrements. A unit span with L>1 saves a full limb.
    assert 179 * 2 - 2 * (51 - 1) - len(single) == 256
    return work, total


def tree(k, l):
    e = (0, k % 2, 0, k // 2)[l]
    r = HEIGHT[l] - e
    mods = groups(k)[l + 1]
    assert len(mods) == r - 1 + (l < 3)

    def sib(m):
        return 24 if m & (m - 1) == 0 else 91

    base = 11 + 3 * e + 47 * r + sum(sib(m) + 1 for m in mods[: r - 1]) + 6
    mx = 0
    for x in range(SIZE[l]):
        if int(x >= CUT[l]) != e:
            continue
        i = x - e * (CUT[l] // 2)
        assert 0 <= i >> r < 2
        tail = sib(mods[-1]) + 8 + (i >> r) if l < 3 else 0
        mx = max(mx, base + (i % (1 << r)).bit_count() + tail)
    assert mx
    return mx


def jump_to(pc, o):
    if o & 127 == 99:
        x = (
            (o >> 31 << 12)
            | (o >> 7 & 1) << 11
            | (o >> 25 & 63) << 5
            | ((o >> 8) & 15) << 1
        )
        return pc + x - ((x >> 12) << 13)
    assert o & 127 == 111
    x = (
        (o >> 31 << 20)
        | (o >> 12 & 255) << 12
        | (o >> 20 & 1) << 11
        | (o >> 21 & 1023) << 1
    )
    return pc + x - ((x >> 20) << 21)


def routes(ops, start, stop, covered):
    # Stop on entry to a designated cut or on the first back edge.
    end = stop
    pending = [(start, 0, 0, set())]
    out = set()
    while pending:
        pc, ordinary, blocks, seen = pending.pop()
        if seen and (pc in end or pc <= start):
            out.add((pc, ordinary, blocks))
            continue
        assert pc not in seen and 4096 <= pc < 12592 and pc % 4 == 0
        covered.add(pc)
        seen = seen | {pc}
        o = ops[(pc - 4096) // 4]
        opcode = o & 127
        if o == 0x73:
            # HALT sites from the reject blocks and KeyExitSteps.
            # Every other ECALL is a single-block HASH by the packet proof.
            if pc in (
                4380,
                6492,
                7644,
                8076,
                8416,
                8792,
                8916,
                11444,
                11884,
                12208,
                12588,
            ):
                out.add((0, ordinary + 1, blocks))
                continue
            blocks += 1
        else:
            assert opcode != 103
            ordinary += 4 if opcode in (51, 59) and o >> 25 == 1 else 1
        if opcode in (99, 111):
            pending.append((jump_to(pc, o), ordinary, blocks, seen))
        if opcode != 111:
            pending.append((pc + 4, ordinary, blocks, seen))
    return sorted(out)


def image_gates(ops, data):
    """Draw, decoded digit pointers and the no-return coverage prefix."""

    def words(lo, hi):
        return ops[(lo - 4096) // 4 : (hi - 4096) // 4]

    # Include the 73 split decoder words. The three later ECALLs halt.
    systems = [
        (8188 + 4 * j, op) for j, op in enumerate(words(8188, 8920)) if op & 127 == 115
    ]
    assert systems == [(pc, 0x73) for pc in (8280, 8416, 8792, 8916)]
    assert words(8268, 8280) == (imm(5, 0, 0), imm(11, 0, 64), imm(12, 10, 64))
    for pc, _ in systems[1:]:
        assert words(pc - 8, pc) == (imm(5, 0, 1), imm(10, 0, 1))
    assert words(8400, 8408) == (ld(7, 4, 24), branch(6, 29, 7, 16))
    assert words(8808, 8828) == (
        ld(3, 4, 40),
        shl(11, 3, 3),
        lui(5, 0x4000),
        add(11, 11, 5),
        imm(10, 4, 104),
    )
    assert words(8828, 8844) == (
        ld(5, 10, 0),
        ld(6, 10, 8),
        imm(7, 0, 9),
        imm(12, 0, 0),
    )
    assert words(8844, 8892) == (
        ld(13, 11, 0),
        ld(14, 10, 16),
        imm(13, 13, -10),
        imm(15, 13, 1024 + 63, 5),
        word(51, 13, 7, 13, 15),
        word(51, 13, 0, 13, 32 + 5),
        add(13, 14, 13),
        bor(12, 12, 13),
        imm(10, 10, 8),
        imm(11, 11, 8),
        imm(7, 7, -1),
        branch(1, 7, 0, -44),
    )
    assert words(8892, 8908) == (
        word(51, 12, 7, 12, 6),
        word(51, 12, 4, 12, 6),
        imm(12, 12, 1, 3),
        branch(1, 12, 0, 16),
    )
    checks = 0
    for l, (plain, width, short, v) in enumerate(ROWS):
        base = 0x2700 + 272 * l
        row = unpack_from("<34Q", data, base)
        nx = row[0] * 2**64 + row[1]
        assert row[3] == 128070 * row[4] and row[3] * nx < 2**144
        assert 0 < row[4] < 2**16 and 0 < nx < 2**112
        # Coefficient of z^v in the product of the digit polynomials.
        count = [1] + [0] * v
        for c in range(plain + 9):
            size = width - (c < short)
            count = [sum(count[max(0, j - size + 1) : j + 1]) for j in range(v + 1)]
        assert count[v] == nx
        assert row[5] == plain and row[33] == 0
        pairs = (plain + 1) // 2
        spread = sum(1 << (5 * p) for p in range(10))
        required = sum(16 << (5 * p) for p in range(pairs + 3))
        assert row[13:15] == (spread, required)
        digit_ptr = 0x4000 + 8 * row[5]
        for i in range(9):
            limits = [cap(pairs, width, p, i) for p in range(10)]
            assert limits[pairs + 2] == (width if i < 6 else 1)
            assert digit_ptr == 0x4000 + 8 * (plain + i)
            digit_ptr += 8
            adjusted = row[15 + i]
            assert adjusted == 10 * spread + sum(
                (16 - min(x, 15)) << (5 * p) for p, x in enumerate(limits)
            )
            for digit in range(width):
                delta = min(0, digit - 10)
                flags = (adjusted + delta * spread) & (2**64 - 1)
                hits = sum(
                    16 << (5 * p) for p in range(pairs + 3) if digit >= limits[p]
                )
                assert flags & required == hits
                checks += 1
        assert digit_ptr == 0x4000 + 8 * (21 + l % 2)
    assert checks == 1746
    print("draw HASH", 8280, "coverage", 8828, 8904, "lane checks", checks)


def image_leaf_and_top(ops):
    """Check the final endpoint loads and the inherited base-five code."""

    def match(pc, *expected):
        n = (pc - 4096) // 4
        assert ops[n : n + len(expected)] == expected

    match(10820, imm(6, 25, -3), word(51, 6, 5, 24, 6), shl(6, 6, 40), bor(5, 5, 6))
    for j in range(6):
        match(10848 + 8 * j, ld(5, 20, 8 * j), sd(5, 10, 16 + 8 * j))

    def rem(d, a):
        return word(51, d, 7, a, 32 + 17)

    match(
        12068,
        imm(17, 0, 5),
        ld(10, 0, 32),
        ld(11, 0, 40),
        rem(10, 10),
        rem(11, 11),
        add(10, 10, 11),
        shr(11, 20, 19),
        rem(12, 21),
        shl(12, 12, 1),
        add(11, 11, 12),
        rem(11, 11),
        imm(10, 10, 5),
        sub(10, 10, 11),
        rem(10, 10),
        shl(10, 10, 19),
    )
    assert 2**64 % 5 == 1 and 2**45 % 5 == 2


def image_detail(ops, data):
    """Check the variable charges and the two extra stage cuts."""

    def extension(first, end):
        groups = {}
        for pc in range(first, end, 4):
            word = ops[(pc - 4096) // 4]
            if word & 127 in (51, 59) and word >> 25 == 1:
                groups.setdefault((word >> 12) & 7, []).append(pc)
        return groups

    ring = extension(4728, 5856)
    top = extension(12000, 12276)
    assert ring == {
        0: [5140],
        3: [5136],
        5: [4904, 4920, 4984]
        + [n + j for n in range(5192, 5513, 80) for j in (0, 16)]
        + [5592, 5668, 5732, 5796],
        7: [4916, 4980, 5044, 5128, 5132]
        + [n + j for n in range(5188, 5509, 80) for j in (0, 16)]
        + [5588, 5664, 5728, 5792],
    }
    assert top == {
        0: [12036, 12040, 12148, 12152],
        3: [12032, 12144],
        7: [12080, 12084, 12096, 12108, 12120],
    }
    assert extension(7260, 7420) == {7: [7396]}
    assert sum(map(len, ring.values())) == 38 and sum(map(len, top.values())) == 11
    for i, (plain, width, cuts, _) in enumerate(ROWS):
        row = unpack_from("<12Q", data, 0x2700 + 272 * i)
        assert row[5:9] == (plain, width - 1, cuts, CUT[i])
        assert row[11] == HEIGHT[i]

    # Exhaustion of the last positive digit excludes 10640 at the back edge.
    assert routes(ops, 10672, (10772,), set()) == [
        (10468, 27, 1),
        (10640, 15, 1),
        (10772, 27, 1),
    ]
    assert routes(ops, 10468, (10640, 10772), set()) == [
        (10468, 55, 0),
        (10640, 43, 0),
        (10772, 55, 0),
    ]
    assert routes(ops, 10772, (10912,), set()) == [(10912, 34, 1)]
    assert routes(ops, 10912, (11008,), set()) == [(11008, 18, 0), (11008, 26, 1)]
    for pc in (10672, 10908, 10960):
        assert ops[(pc - 4096) // 4] == 0x73
    print("M operations", "ringDigits", 38, "top", 11, "owner root", 1)


def image_checks(directory):
    """Check all acyclic pieces outside the separately proved split decoder."""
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
    for k in range(4):
        fields = list(records(k))
        for i, rec in enumerate(fields):
            j = i if i < 143 else i + 36 * k
            assert unpack_from("<4Q", data, 0x2B40 + 32 * j) == rec
    ops = struct_unpack("<2124I", code)
    image_gates(ops, data)
    image_leaf_and_top(ops)
    image_detail(ops, data)
    seen = set()

    def check(start, end, cycles, hashes=0, *, back=None, halt=None, extra=()):
        """All outcome triples, with PC 0 denoting HALT."""

        def alts(pc, c):
            return [(pc, n, hashes) for n in (c if isinstance(c, tuple) else (c,))]

        expected = alts(end, cycles) + list(extra)
        if back is not None:
            expected += alts(back, cycles)
        if halt is not None:
            expected += alts(0, halt)
        cuts = tuple(x for x, _, _ in expected if x > start)
        actual = routes(ops, start, cuts, seen)
        assert sorted(expected) == actual, (start, actual)

    # Digest, profile, ring digits, high strip and the two division loops.
    check(4096, 4392, 88, 1, halt=89)
    check(4392, 4728, (66, 71, 75, 76))
    check(4728, 5856, 396)
    check(5856, 5888, 8)
    check(5888, 5908, 5, back=5888)
    check(5908, 5936, 7)
    for a in (5936, 6224):
        check(a, a + 16, 4)
        check(a + 16, a + 52, 15, back=a + 16)
        check(a + 52, a + 68, (2, 3, 4))
        check(a + 68, a + 140, (10, 18))
        check(a + 140, a + 252, (12, 16, 17))
        check(a + 252, a + 256, 1, back=a)
    check(6192, 6224, 11)
    check(6480, 6496, 1, halt=4)

    # Ring and owner. For a power-of-two modulus only the short exit occurs.
    check(6496, 6588, 23)
    check(6588, 6672, (19, 20, 21), back=6588)
    check(6672, 6928, 21)
    check(6756, 6928, (44, 45), 1)
    check(6928, 7040, (29, 30), 1, back=6928)
    check(7040, 7100, 15, extra=[(7200, 15, 0)])
    check(7100, 7200, 27, 1, back=7100)
    check(7200, 7260, (9, 15), back=6756)
    check(7260, 7420, 42, 1)
    check(7420, 7464, 11)
    for a in (7464, 7896, 11264, 11704):
        check(a, a + 228, (24, 91), halt=91)
    check(7692, 7896, (48, 49), 1, back=7464)
    check(8124, 8176, (8, 9))
    check(8176, 8188, 3)

    # Include both branch outcomes even when arithmetic forbids one.
    draw = (59, 61, 62, 63, 65, 66)
    check(8188, 8420, draw, 1, halt=tuple(x + 3 for x in draw))
    check(8712, 8844, 42, halt=33)
    check(8844, 8892, 15, back=8844)
    check(8892, 8920, 4, halt=7)
    check(8920, 8936, 4)
    check(8936, 9088, 38)
    check(9088, 9164, 1, extra=[(9088, 21, 1)])
    check(9164, 9212, 12, back=8936)
    check(9212, 9652, (97, 110))
    check(9652, 9656, 1)
    check(9960, 10092, 33)
    check(10396, 10468, 18)
    for a in (9656, 10092, 10468):
        check(a, a + 168, 42)
        check(a + 168, a + 172, 1, extra=[(a + 256, 1, 0)])
        check(a + 172, a + 256, 23, 1, back=a + 172)
        check(a + 256, a + 304, 12, back=a)

    # Leaf, parents, handoff and comparison. Include the final HALT.
    check(10772, 11008, 52, 1, extra=[(11008, 60, 2)])
    check(11008, 11064, (11, 14))
    check(11064, 11264, (47, 48), 1)
    check(11492, 11696, (48, 49), 1, back=11264)
    check(11696, 11704, 2, extra=[(11984, 2, 0)])
    check(11932, 11984, (8, 9))
    check(11984, 12000, 4, back=8188)
    check(12000, 12276, (94, 95), halt=86)
    check(12276, 12416, 41, 3)
    check(12416, 12552, 49)
    check(12552, 0, 10)
    assert seen == set(range(4096, 12592, 4)) - set(range(8420, 8712, 4))
    print("image", len(seen), "words plus 73 SplitDecoder words")


def stages(paths, pre, pieces):
    """Compute one common digest cost and the four ordinary Tail bounds."""
    digest = max(pre) - 256
    assert digest == 91165
    tails = []
    for k, path in enumerate(paths):
        a, b = k % 2, k // 2
        owner = 16 + 73 * (4 + a + b)
        costs = []
        for l, (plain, width, _, v) in enumerate(ROWS):
            through, columns, leaf = pieces[l]
            dmin = max(0, v - 9 * (width - 1))
            split = 34 * (l in (1, 2))
            c1 = through + columns - 2 * dmin - 27
            c2 = 27 + 2 * 55 + split
            c3 = leaf - split + path[l]
            assert through + 3 <= c1
            for t in range(3):
                # The last positive digit is in the last group of three.
                suffix = 27 + 55 * t
                assert through + columns - 2 * dmin - suffix <= c1
                assert suffix + split <= c2
            assert c1 + c2 + c3 == through + columns + leaf + path[l] + 110 - 2 * dmin
            costs.append(c1 + c2 + c3)
        tails.append(18593 + owner + sum(costs) + 195)
        print("profile", k, "owner", owner, "layers", *costs, "tail", tails[-1])
    assert tails == [112804, 112808, 112807, 112811]
    assert digest + max(tails) == 203976 <= 204005


def report():
    check_counts()
    pre = []
    paths = []
    for k in range(4):
        work, u = unpack(k)
        assert len(list(records(k))) == 179
        pre.append(88 + (66, 71, 75, 76)[k] + 396 + u)
        paths.append([tree(k, l) for l in range(4)])
        print(
            "profile",
            k,
            "limbs",
            work,
            "unpack",
            u,
            "prefix",
            pre[k],
            "paths",
            *paths[k],
        )
        a, b = k % 2, k // 2
        hs = [1, 544, 4 + a + b]
        for l, (p, _, _, V) in enumerate(ROWS):
            r = HEIGHT[l] - (0, a, 0, b)[l]
            hs.append(1 + V + 1 + (l in (1, 2)) + r)
        hs.append(3)
        assert (
            hs == [1, 544, 4 + a + b, 445, 408 - a, 445, 407 - b, 3] and sum(hs) == 2257
        )
    assert max(pre) == 91421
    pieces = []
    total = max(pre) + 18593 + (451 + 3) + (95 + 41 + 49 + 10)
    for l, (p, _, _, V) in enumerate(ROWS):
        fixed = 4 + 9 * (42 + 1 + 12) + 97 + 1 + 33 + 18
        assert fixed == 648
        chains = fixed + (38 + 1 + 12) * p + 13 * (p % 2) + 23 * V
        leaf = 52 + 8 * (l in (1, 2))
        path = max(costs[l] for costs in paths)
        split = (11928, 10968, 11903, 10993)[l]
        check = 42 + 9 * 15 + 4
        cost = 66 + split + check + chains + leaf + path
        pieces.append((66 + split + check, chains, leaf))
        assert max(69, 66 + split + max(33, check + 3)) <= cost
        total += cost
        print(
            "layer",
            l,
            "split",
            split,
            "chains",
            chains,
            "leaf",
            leaf,
            "path",
            path,
            "ordinary",
            cost,
        )
    stages(paths, pre, pieces)
    full = total + 130 * 2257
    assert total == 204005 <= 249504 and full == 497415
    assert 5024 * 2257 <= 11340992 < 5024 * 2258 and full < 200 * 2752
    print("ordinary", total, "cycles", full, "room", 200 * 2752 - full)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--image-dir", type=Path, help="Directory with code.bin and data.bin"
    )
    args = parser.parse_args()
    report()
    if args.image_dir is not None:
        image_checks(args.image_dir)
