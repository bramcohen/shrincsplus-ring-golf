"""Exact local checks of the 2,752 signer's leaf and offer computations.

The default mode checks integer formulas. With --image also read
SignImage2752.lean on stdin and compare with its emitted instructions.
All test data are synthetic. No external oracle and no signing keys.
"""

import argparse
import json
from collections import Counter
from functools import cache
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from Uniform2754WorkerThreeSignerSlots import (
    Image,
    SIZE,
    CARRY,
    STATE,
    MASK,
    check_export,
    copy_top,
)
from Uniform2754WorkerThreeRingTrace import (
    add,
    branch,
    imm,
    ld,
    lui,
    sd,
    shl,
    shr,
    sub,
    word,
)
from Uniform2754WorkerThreeUpperCuts import ROWS, slots, schedule
from Uniform2754WorkerThreeSelection import (
    RETURN,
    project,
    LOW,
    test_layout,
    single_walk,
)

FIELD = 131 * 2**121 - 33
DIGITS = 0x42000
OFFER = (0x20EC, 0x2648, 0x2C10, 0x316C)
LEAVES = (0x3E08, 0x491C, 0x5420, 0x5E04)
GROUP = (0x3E24, 0x4938, 0x543C, 0x5E20)
MADD = (0x4134, 0x4C60, 0x5750, 0x6164)
COUNTS = (0x28000, 0x10000) * 2
NX = (
    3200990800998976256042389329134010,
    3133848225165727269093951078903182,
    3125430406857011707020086152918290,
    3148529139868753445447607718517575,
)
SHIFTS = (9, 19, 28, 37)
POS = (381, 982, 323, 405)
PLACE = sum(x << e for x, e in zip(POS, (0, 9, 19, 28)))


TREE = (0x3748, 0x41EC, 0x4D18, 0x5808)
ADJUST = (0x21D8, 0x2734, 0x2CFC, 0x3258)
GATE = (0x21EC, 0x2748, 0x2D10, 0x326C)
NO = (0x2214, 0x2770, 0x2D38, 0x3294)
HIT = (0x221C, 0x2778, 0x2D40, 0x329C)
STARTS = (0x22B0, 0x280C, 0x2DD4, 0x3338)
REFUSE = (0x262C, 0x2BF4, 0x3150, 0x372C)


def jal(d, delta):
    assert -(1 << 20) <= delta < 1 << 20 and delta % 4 == 0
    v = delta % (1 << 21)
    return (
        111
        + (d << 7)
        + (v & 0xFF000)
        + ((v >> 20) << 31)
        + (((v >> 11) & 1) << 20)
        + (((v >> 1) & 1023) << 21)
    )


def inherited(vm):
    """Independently encode the three kinds of inherited loops."""
    checked = set()

    def compare(pc, words):
        for i, x in enumerate(words):
            p = pc + 4 * i
            assert p not in checked and vm.ops[(p - 4096) // 4] == x, (hex(p), hex(x))
            checked.add(p)

    rows = [
        imm(5, 0, 1),
        sd(5, 10, 512),
        imm(14, 12, -1),
        shl(15, 12, 3),
        imm(16, 0, 1),
        imm(17, 10, 512),
        lui(30, 8192),
        add(29, 17, 30),
        word(51, 5, 0, 16, 32 + 14),
        branch(6, 5, 13, 8),
        imm(5, 13, 0),
        imm(5, 5, 4),
        imm(5, 5, -4, 7),
        shl(5, 5, 3),
        add(31, 17, 5),
        imm(28, 17, 0),
        sub(30, 17, 15),
        imm(10, 29, 0),
        imm(7, 0, 0),
    ]
    for offset in range(0, 32, 8):
        rows.extend(
            [
                ld(5, 28, offset),
                ld(6, 30, offset),
                add(7, 7, 5),
                sub(7, 7, 6),
                sd(7, 10, offset),
            ]
        )
    rows.extend(
        [
            imm(28, 28, 32),
            imm(10, 10, 32),
            imm(30, 30, 32),
            branch(6, 28, 31, 0x14AC - 0x1508),
            imm(17, 29, 0),
            imm(16, 16, 1),
            branch(7, 11, 16, 0x1478 - 0x1514),
            0x8067,
        ]
    )
    compare(0x1460, rows)
    half_loop = [
        lui(7, 8192),
        sub(11, 11, 7),
        imm(28, 11, 0),
        ld(5, 11, 0),
        branch(6, 10, 5, 16),
        sub(10, 10, 5),
        imm(11, 11, -8),
        jal(0, -16),
        sub(6, 28, 11),
        shr(6, 6, 3),
        sd(6, 13, 0),
        imm(13, 13, 8),
        imm(14, 14, -1),
        branch(1, 14, 0, -48),
        0x8067,
    ]
    compare(0x20B0, half_loop)
    seek = [
        ld(5, 8, 0),
        ld(15, 9, 0),
        word(51, 7, 0, 5, 32 + 15),
        word(51, 28, 3, 5, 32 + 15),
        branch(6, 12, 28, 40),
        branch(1, 12, 28, 8),
        branch(6, 11, 7, 32),
        word(51, 29, 3, 11, 7),
        sub(11, 11, 7),
        sub(12, 12, 28),
        sub(12, 12, 29),
        imm(8, 8, 8),
        imm(9, 9, -8),
        jal(0, -52),
        imm(10, 11, 0),
        imm(11, 12, 0),
        imm(12, 15, 0),
    ]
    for pc in HIT:
        compare(pc + 20, seek)
    assert (len(rows), len(half_loop), len(seek), len(checked)) == (47, 15, 17, 130)
    print("counts, half, four bucket loops", len(checked))

    for pc, l in ((0x10EC, 3), (0x1100, 0)):
        _, w, _, v = ROWS[l]
        compare(
            pc,
            [
                lui(10, COUNTS[l]),
                imm(11, 0, 11),
                imm(12, 0, w),
                imm(13, 0, v),
                jal(1, 0x1460 - pc - 16),
            ],
        )
    compare(
        0x1114,
        [
            lui(3, 0x26000),
            imm(3, 3, 512),
            lui(4, 0x24000),
            imm(4, 4, 176),
            lui(5, 0x27000),
            imm(5, 5, 512),
            imm(6, 0, 398),
            ld(7, 3, 0),
            ld(8, 4, 0),
            sub(7, 7, 8),
            sd(7, 5, 0),
            imm(3, 3, 8),
            imm(4, 4, 8),
            imm(5, 5, 8),
            imm(6, 6, -1),
            branch(1, 6, 0, -32),
        ],
    )
    assert len(checked) == 156
    print("count callers and narrow row", 26)


def pc_checks(vm, directory):
    """Check direct callers and loop targets even without a manifest."""

    def at(pc):
        return vm.ops[(pc - 4096) // 4]

    labels = {"half": 0x20B0, "narrow": 0x1130, "counts": 0x1460}
    for l in range(4):
        for name, pcs in (
            ("tree", TREE),
            ("offer", OFFER),
            ("adjust", ADJUST),
            ("gate", GATE),
            ("no", NO),
            ("hit", HIT),
            ("starts", STARTS),
            ("refuse", REFUSE),
        ):
            labels[str((name, l))] = pcs[l]
        leaf, group, madd = LEAVES[l], GROUP[l], MADD[l]
        pc = TREE[l] + 12
        assert at(pc) == jal(1, leaf - pc)
        assert group == leaf + 28 and at(group) == imm(6, 0, 12)
        assert at(madd - 8) == branch(1, 20, 0, group - (madd - 8))
        calls = [
            pc for pc in range(group, madd, 4) if (at(pc) & 4095) == (111 + 31 * 128)
        ]
        assert len(calls) == 2
        for pc in calls:
            assert at(pc) == jal(31, madd - pc)
        end = TREE[l + 1] if l < 3 else 0x621C
        assert end == madd + 46 * 4
        assert all(at(madd + i) == at(MADD[0] + i) for i in range(0, 46 * 4, 4))
    # Owner variants call offer 0. Lower trees call the next layer.
    for pc, l in (
        (0x7B94, 0),
        (0x8378, 0),
        (0x8BDC, 0),
        (0x3D74, 1),
        (0x4888, 2),
        (0x538C, 3),
    ):
        addr = OFFER[l]
        high = (addr + 2048) & -4096
        assert at(pc - 4) == lui(8, high)
        assert at(pc) == word(103, 1, 0, 8, (addr - high) % 4096)
    if directory:
        check_export(vm, directory)
        manifest = json.loads((directory / "manifest.json").read_text())
        for name, pc in labels.items():
            assert manifest["labels"][name] == pc, name
        print("upper labels in manifest", len(labels))
    print("leaf, group, multiply-add and offer PCs", 4 * 4)


class BankedImage(Image):
    """Check store destinations, including writes by the HASH stub."""

    building = False
    stored = 0

    def put(self, p, x, n=8):
        if self.building:
            assert n == 8 and 0x10000 <= p <= 0x40000 - n
            self.stored += 1
        else:
            assert p + n <= 0x10000 or p >= 0x40000
        super().put(p, x, n)


def top_examples(vm):
    # Separate local examples. The generated inputs differ between them.
    vm.reset()
    vm.run(0x1000, LEAVES[3])
    assert vm.x[2] == STATE and vm.x[11] == 0 and vm.get(0xB2008) == 0
    n, starts, tree = test_layout(3, vm)
    single_walk(3, vm, n, starts, tree)
    copy_top(vm)
    assert not any(vm.mem[0x10000:0x40000])
    print("sample HT3, saved copy and leaf writes disjoint from count banks")


def widths(l):
    p, w, s, _ = ROWS[l]
    return tuple(w - int(i < s) for i in range(p + 9))


@cache
def ways(w):
    if not w:
        return (1,)
    tail = ways(w[1:])
    a = [sum(tail[max(0, t - w[0] + 1) : t + 1]) for t in range(len(tail) + w[0] - 1)]
    assert max(a) < 2**58
    return tuple(a)


def count(w, t):
    return ways(w)[t] if 0 <= t < len(ways(w)) else 0


def check_tables(vm):
    if vm:
        vm.reset()
        vm.building = True
        vm.run(0x10EC, 0x1154, limit=120000)
        vm.building = False
        assert vm.stored == 398 + sum(
            1 + sum((min(v, j * (w - 1)) + 4) & -4 for j in range(1, 12))
            for w, v in ((43, 397), (54, 435))
        )
        print("count stores", vm.stored)
    cells = 0
    for l in (0, 3):
        _, w, _, v = ROWS[l]
        for j in range(12):
            p = COUNTS[l] + 8192 * j + 512
            end = (min(v, j * (w - 1)) + 4) & -4 if j else 1
            for t in range(-w, v + 4):
                z = count((w,) * j, t) if t < end else 0
                if t < ((v + 4) & -4):
                    assert z == count((w,) * j, t)
                if vm:
                    assert vm.get(p + 8 * t) == z, (l, j, t)
                cells += 1
    for t in range(398):
        p = COUNTS[3] + 8192 * 11 + 512 + 4096 + 8 * t
        z = count((42,) + (43,) * 10, t)
        assert z == count((43,) * 11, t) - count((43,) * 10, t - 42)
        if vm:
            assert vm.get(p) == z
        cells += 1
    print("table cells", cells)


def halves(l):
    w = widths(l)
    return w[:11], w[11:]


@cache
def buckets(l):
    *_, v = ROWS[l]
    left, right = halves(l)
    xs = [count(left, t) * count(right, v - t) for t in range(v + 1)]
    assert sum(xs) == NX[l]
    return xs


def half(w, s, r):
    digits = []
    while w:
        for i in range(w[0]):
            block = count(w[1:], s - i)
            if r < block:
                digits.append(i)
                s -= i
                w = w[1:]
                break
            r -= block
        else:
            raise AssertionError
    assert s == r == 0
    return digits


def decode(l, r):
    left, right = halves(l)
    *_, v = ROWS[l]
    for t, size in enumerate(buckets(l)):
        if r < size:
            a, b = divmod(r, count(right, v - t))
            return half(left, t, a) + half(right, v - t, b)
        r -= size
    raise AssertionError


def screen(l, d):
    p, w, _, v = ROWS[l]
    m = (p + 1) // 2
    assert sum(d) == v and all(0 <= x < y for x, y in zip(d, widths(l), strict=True))
    starts = sum(x == y - 1 for x, y in zip(d, widths(l), strict=True))
    hits = {schedule(m, i, j) for i in range(9) for j in range(d[p + i])}
    return starts <= 2 and hits == set(range(m + 3))


def offers(l, vm):
    n, c = NX[l], CARRY[l]
    limit = (2**24 // 131) * c
    assert (1 << 175) // n <= MASK and limit * n < 1 << 144
    u, v = (1 << 127) + 431, (1 << 124) + 123
    packet = (
        4
        + (l << 8)
        + (POS[l] << 12)
        + ((PLACE >> SHIFTS[l]) << 64)
        + (u << 128)
        + (v << 256)
    )
    p = 0
    probes = []
    for i, block in enumerate(buckets(l)):
        if block:
            for j in (p, p + block // 3, p + block - 1):
                q = (i * 3571 + j) % limit
                probes.append((j + q * n, q % c, 13 if j == p else 12))
        p += block
    for x in (
        0,
        n - 1,
        n,
        n + 1,
        (limit - 1) * n,
        limit * n - 1,
        limit * n,
        (1 << 144) - 1,
    ):
        for carry in (x // n % c, (x // n + 1) % c):
            probes.append((x, carry, 0))
    stats = Counter()
    for index, (x, target, pad) in enumerate(probes):
        q, r = divmod(x, n)
        est = ((x >> 80) * ((1 << 175) // n)) >> 95
        assert est <= q <= est + 1
        stats["corrected"] += q - est
        stats[("correction", index % 3 if pad else 3)] += q - est
        status = 0
        new = pad
        d = None
        if q < limit and q % c == target:
            d = decode(l, r)
            if screen(l, d):
                status = 1
                stats["accept"] += 1
            else:
                new += 1
                if new == 14:
                    status = 4
                stats["stop" if status else "refuse"] += 1
        else:
            stats["skip"] += 1
        if vm is None:
            continue
        for variant in range(2 if l else 1):
            vm.reset()
            vm.x[1] = RETURN
            vm.x[12:14] = u & MASK, u >> 64
            vm.x[15:17] = v & MASK, v >> 64
            vm.put(STATE + 32, target)
            vm.put(STATE + 40, pad)
            # Change every strictly lower field, holding sigma_l fixed.
            lower_mask = (1 << (0 if l == 0 else SHIFTS[l - 1])) - 1
            vm.put(4320, PLACE & ~lower_mask if variant else PLACE)
            for i, y in enumerate(POS):
                vm.put(4328 + 8 * i, 0 if variant and i < l else y)
            if variant:
                stats["replay"] += 1
                for j in range(len(widths(l))):
                    vm.put(DIGITS + 8 * j, MASK)
            seen = []

            def answer(key):
                seen.append(key)
                return x + (((1 << 112) - 1) << 144)

            events = []
            positions = {ADJUST[l] - 12, ADJUST[l], GATE[l], HIT[l], REFUSE[l], NO[l]}

            def trace(pc, w):
                if pc not in positions:
                    return
                events.append(pc)
                if pc in (ADJUST[l] - 12, ADJUST[l]):
                    assert (
                        vm.x[6] == est and (vm.x[11] + (vm.x[12] << 64)) == x - est * n
                    )
                    assert vm.x[8] + (vm.x[9] << 64) == n
                if pc == GATE[l]:
                    assert vm.x[6] == q and (vm.x[11] + (vm.x[12] << 64)) == r
                if pc == HIT[l]:
                    assert vm.x[6] == vm.x[7] == target
                if pc == REFUSE[l]:
                    assert vm.get(STATE + 40) == pad

            vm.run(OFFER[l], RETURN, reply=answer, trace=trace)
            expected = [ADJUST[l] - 12]
            if q > est:
                expected.append(ADJUST[l])
            expected.append(GATE[l])
            if d is not None:
                expected.append(HIT[l])
                if new != pad:
                    expected.append(REFUSE[l])
            if not status:
                expected.append(NO[l])
            assert events == expected, (l, x, events, expected)
            assert seen == [packet]
            assert vm.x[2] == STATE and vm.x[10] == status and vm.get(STATE + 40) == new
            assert vm.get(STATE + 32) == target
            if d is not None:
                assert [vm.get(DIGITS + 8 * i) for i in range(len(d))] == d
    cases = ("accept", "refuse", "stop", "skip", "corrected")
    assert all(stats[k] > 0 for k in cases)
    split = [stats[("correction", i)] for i in range(4)]
    assert sum(split) == stats["corrected"] and split[-1] == 8 and stats["skip"] == 10
    print("offer", l, len(probes), *(stats[k] for k in cases))
    print("corrections by group", *split)
    if vm and l:
        assert stats["replay"] == len(probes)
        print("replays with other lower fields", stats["replay"])
    return len(probes)


def multiply(vm):
    samples = corrections = 0
    for a in (0, 1, (1 << 64) - 1, (1 << 128) + 23, FIELD - 34, FIELD - 1):
        for b in (1, 22, 264, 1 << 32):
            for d in (0, 1, (1 << 32) - 1, FIELD - 1):
                q, r = divmod(a * b + d, FIELD)
                q0 = ((a * b + d) >> 121) // 131
                assert q0 <= q <= q0 + 1 and q <= b
                corrections += q != q0
                if vm:
                    vm.reset()
                    vm.x[13:16] = [a >> (64 * j) & MASK for j in range(3)]
                    vm.x[16:19] = [d >> (64 * j) & MASK for j in range(3)]
                    vm.x[19] = b
                    vm.x[26] = 131
                    vm.x[31] = RETURN
                    pc0 = MADD[samples % 4]
                    outcomes = []

                    def trace(pc, w):
                        if pc == pc0 + 0x84:
                            assert vm.x[25] == q0
                            assert vm.x[22] == ((a * b + d - q0 * FIELD + 33) >> 121)
                            outcomes.append(vm.x[22] >= 131)
                        if pc == pc0 + 0x88:
                            outcomes.append(True)

                    vm.run(pc0, RETURN, trace=trace)
                    assert outcomes == ([True, True] if q != q0 else [False])
                    assert vm.x[25] == q
                    assert sum(vm.x[13 + j] << (64 * j) for j in range(3)) == r
                samples += 1
    assert corrections == 3
    print("multiply-add", samples, "corrections", corrections)


def fixture(packet):
    assert 0 <= packet < 1 << 512
    # Vary low words and both values of bit 128 of the retained node.
    x = packet % ((1 << 63) - 25)
    y = (packet >> 64) % ((1 << 63) - 45)
    return x + (y << 64) + ((130 if x & 1 else 126) << 128) + ((MASK - x) << 192)


def leaf_group(vm, l, first):
    p, _, _, _ = ROWS[l]
    m = (p + 1) // 2
    table = slots(p)
    g = min(SIZE[l] - first, 12)
    target = first + g // 2
    tree = PLACE >> SHIFTS[l]
    requests = []

    def answer(q):
        requests.append(q)
        return fixture(q)

    stream = sum(
        answer(1 + (l << 12) + ((first // 12) << 16) + (t << 28) + (tree << 64))
        << (256 * t)
        for t in range(g + 1)
    )
    coef = []
    for _ in range(2 * g + 1):
        stream, x = divmod(stream, FIELD)
        coef.append(x)

    triples = {}
    kept = {}
    for leaf in range(first, first + g):
        ends = []
        marks = []
        for c, w in enumerate(widths(l)):
            i = 22 * (leaf - first) + c + 1
            y = sum(z * pow(i, a, FIELD) for a, z in enumerate(coef)) % FIELD
            marks.append(y)
            for s in range(w - 1):
                fields = [y]
                if c >= p:
                    u, v = table[schedule(m, c - p, w - 2 - s)]
                    fields.extend((ends[u], 0 if v is None else ends[v]))
                q = (l << 12) + (leaf << 16) + (c << 28) + (s << 33) + (tree << 64)
                for j, v in enumerate(fields):
                    q += ((v >> 128) << (40 + j)) + ((v & LOW) << (128 + 128 * j))
                y = project(answer(q), 121)
                marks.append(y)
            ends.append(y)
        triples[leaf] = ends[-3:]
        if l == 3 or leaf == target:
            kept[leaf] = marks

    if vm:
        vm.reset()
        vm.x[1] = RETURN
        vm.x[11] = tree
        vm.put(4328 + 8 * l, target)
        vm.put(16, 0, 16)
        vm.run(LEAVES[l], GROUP[l])
        # Only enter at group boundaries, with both running indices.
        vm.x[3] = 0x80000 + 72 * first
        vm.x[4] = first
        calls = 0

        def ask(q):
            nonlocal calls
            assert requests[calls] == q, (l, first, calls, hex(q), hex(requests[calls]))
            calls += 1
            return fixture(q)

        vm.run(GROUP[l], GROUP[l] + 4)
        end = vm.run(GROUP[l] + 4, (GROUP[l], RETURN), limit=2000000, reply=ask)
        assert end == (GROUP[l] if first + g < SIZE[l] else RETURN)
        assert calls == len(requests)
        assert vm.x[2] == STATE and vm.x[3] == 0x80000 + 72 * (first + g)
        assert [vm.get(0x5000 + 24 * i, 24) for i in range(len(coef))] == coef
        for leaf, tips in triples.items():
            assert [vm.get(0x80000 + 72 * leaf + 24 * i, 24) for i in range(3)] == tips
        for leaf, marks in kept.items():
            for j, z in enumerate(marks):
                if l == 3:
                    i = 945 * leaf + j
                    v = vm.get(0x830000 + 16 * i, 16) + (
                        vm.get(0xE40000 + 4 * i, 4) << 128
                    )
                else:
                    v = vm.get(0x800000 + l * 0x10000 + 24 * j, 24)
                assert v == z, (l, leaf, j)
    return g, len(requests), sum(map(len, kept.values()))


def leaves(vm):
    cases = [
        leaf_group(vm, l, first)
        for l in range(4)
        for first in (0, 12 * ((SIZE[l] - 1) // 12))
    ]
    print(
        "groups",
        len(cases),
        "leaves, calls and marks",
        *(sum(xs) for xs in zip(*cases)),
    )


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--image", action="store_true", help="read SignImage2752.lean on stdin"
    )
    parser.add_argument(
        "--export", type=Path, help="match the signer generator output directory"
    )
    args = parser.parse_args()
    if args.export and not args.image:
        parser.error("--export requires --image")
    vm = BankedImage(sys.stdin.read()) if args.image else None
    if vm:
        print("signer image digests match")
        pc_checks(vm, args.export)
        inherited(vm)
        top_examples(vm)
    multiply(vm)
    leaves(vm)
    check_tables(vm)
    total = sum(offers(l, vm) for l in range(4))
    print("offers total", total)
    if vm:
        print("instruction checks passed")


if __name__ == "__main__":
    main()
