"""Finite address and selection checks for the 2,752-byte sign image.

Default: check the seven heap layouts, edge labels and projections on
synthetic inputs. With --image also check the emitted frames, lazy walks
and a resumed subtree. Standard library only, no keys or hash service.
"""

import argparse
from collections import Counter
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from Uniform2754WorkerThreeRingTrace import branch, bor, imm, ld, lui, sd, shl
from Uniform2754WorkerThreeSignerSlots import (
    Image,
    SIZE,
    HEIGHT,
    CUT,
    MASK,
    STATE,
    JOINS,
)

# Increasing heap bands, each (exclusive end, cap). The root only offers.
CAPS = (
    (
        (2, 0),
        (4, 10611),
        (8, 2430),
        (16, 1214),
        (32, 448),
        (64, 293),
        (128, 129),
        (256, 74),
        (512, 64),
        (1024, 8),
    ),
    (
        (2, 0),
        (4, 9270),
        (8, 2283),
        (16, 1185),
        (32, 627),
        (64, 344),
        (128, 140),
        (256, 81),
        (496, 69),
        (992, 9),
        (1984, 3),
    ),
    (
        (2, 0),
        (4, 10988),
        (8, 2482),
        (16, 1237),
        (32, 458),
        (64, 293),
        (128, 135),
        (256, 105),
        (512, 64),
        (1024, 8),
    ),
    (
        (2, 0),
        (4, 7183),
        (8, 1492),
        (16, 543),
        (32, 263),
        (64, 180),
        (128, 144),
        (206, 140),
        (256, 14),
        (412, 13),
        (824, 5),
    ),
)
OWNER = ((616,), (162, 274), (162, 77, 211))
OFFERS = (898520, 1090041, 1328199, 1, 722181, 722181, 722181)
BEGIN = (0x3758, 0x41FC, 0x4D28, 0x5818, 0x74C0, 0x7C28, 0x840C)
SEEK = (0x3954, 0x4428, 0x4F2C, 0x5A3C, 0x7798, 0x7F7C, 0x87E0)
OFFER = (0x2648, 0x2C10, 0x316C, None, 0x20EC, 0x20EC, 0x20EC)
RETURN = 0x400
LOW = (1 << 128) - 1
META, LISTS = 0x92000, 0xC0000
FRAME, ENTRIES = 0x101000, 0x104000


def shape(k, j):
    depth = j.bit_length() - 1
    if k < 4:
        cap = next(n for t, n in CAPS[k] if j < t)
        mod = next((m for t, m in JOINS[k] if j < t), 0)
    else:
        cap = (0, 9667, 2319, 1183, *OWNER[k - 4])[depth]
        mod = (128, 512, 512, *([16] * (k - 4)), 256, 0)[depth]
    return depth, cap, mod


def frame(k, j):
    return (META if k < 4 else FRAME) + 64 * j


def index(k, j):
    n = SIZE[k] if k < 4 else 1 << k
    assert n <= j < 2 * n
    if k >= 4:
        return j - n
    h = HEIGHT[k] + 1
    x = j - (1 << h) + (n if j < 1 << h else 0)
    e = int(x >= CUT[k])
    assert 0 <= x < n and j == (1 << (h - e)) + x - e * (CUT[k] // 2)
    return x


def header(k, j):
    depth, _, m = shape(k, j)
    if not m:
        return 256 + (k << 12) + (index(k, j) << 16)
    slot = j - (1 << depth)
    h = (HEIGHT[k] if k < 4 else k - 1) - depth
    assert 0 <= h <= 9 and 0 <= slot < 4096
    return (512 + (k << 12) if k < 4 else 1536) + (slot << 16) + (h << 28)


def instruction_sites(vm):
    def words(a, b):
        return vm.ops[(a - 4096) // 4 : (b - 4096) // 4]

    def at(pc, *expected):
        assert words(pc, pc + len(expected) * 4) == expected, hex(pc)

    # HT3 Seek, then use and the fallthrough on the last candidate.
    at(
        0x5A3C,
        branch(0, 4, 6, 24),
        ld(8, 4, 4, 6),
        ld(9, 4, 8, 6),
        branch(7, 8, 9, 0x5CB8 - 0x5A48),
        ld(8, 4, 16, 6),
        branch(0, 8, 0, 0x5B40 - 0x5A50),
    )
    at(
        0x5D60,
        ld(9, 4, 52, 6),
        sd(8, 9, 0, 2),
        imm(9, 9, 4),
        sd(9, 4, 52, 2),
        ld(8, 4, 56, 6),
        branch(6, 9, 8, 0x5D18 - 0x5D74),
        0x00C0006F,
    )
    for begin in BEGIN[4:]:
        at(
            begin + 24,
            imm(5, 0, 0),
            lui(10, 8192),
            imm(11, 0, 64),
            imm(12, 10, 64),
            ld(8, 3, 8),
            sd(8, 10, 8),
        )
    # A hit skips the calls. Every miss sets both fixed packet words.
    at(
        0x6E2C,
        branch(1, 6, 0, 0x6F50 - 0x6E2C),
        ld(6, 2, (4320 - STATE) % 4096),
        shl(6, 6, 8),
        imm(6, 6, 231, 6),
        sd(6, 10, 0),
        sd(0, 10, 16),
    )
    loads = [ld(13 + i, 6 + i // 3, 8 * (i % 3)) for i in range(6)]
    at(
        0x6F78,
        ld(6, 20, 16, 6),
        ld(7, 20, 20, 6),
        *loads,
        shl(15, 15, 40),
        shl(18, 18, 41),
        bor(6, 15, 18),
        imm(6, 6, 1280, 6),
        sd(6, 10, 0),
        *(sd(r, 10, 16 + 8 * i) for i, r in enumerate((13, 14, 16, 17))),
        0x73,
    )
    at(0x7024, 0x8067)
    # RingTrace.check_sign checks the original interval beginning at 69cc.
    for a, b, pc in (
        (0x3094, 0x30AC, 0x6F80),
        (0x3094, 0x312C, 0x7034),
        (0x3130, 0x3194, 0x70D8),
        (0x3194, 0x31A4, 0x713C),
    ):
        assert words(pc, pc + b - a) == words(a + 0x3B00, b + 0x3B00)
    assert [
        pc for pc in range(0x6DA8, 0x7164, 4) if words(pc, pc + 4)[0] & 127 == 115
    ] == [0x6FBC, 0x70A4, 0x7110]
    stores = []
    for w in words(0x7028, 0x7164):
        if w & 127 == 35:
            assert w >> 12 & 7 == 3
            base = w >> 15 & 31
            assert base in (10, 22, 30)
            if base == 10:
                stores.append(((w >> 25) << 5) + (w >> 7 & 31))
    assert stores == [8, 24, 32, 40, 48, 56] * 2


def root_cursor(k, vm, starts):
    """Stop at the dispatch point before reading any child values."""
    pc = SEEK[k]
    caller = vm.x.copy()
    root = frame(k, 1)
    assert vm.get(root + 4, 4) == vm.get(root + 8, 4)
    for step in range(1, 5):
        side = step % 2
        for cur in (0, starts[3 - side] + 32):
            vm.x = caller.copy()
            vm.put(root + 24, step, 4)
            vm.put(root + 28, cur, 4)
            path = []
            at = vm.run(pc, (pc + 68, pc + 96, pc + 220), trace=lambda p, w: path.append(p))
            assert path[:2] == [pc, pc + 24]
            assert vm.x[9] == frame(k, 2 + side)
            assert vm.x[8] == frame(k, 3 - side)
            if cur:
                assert at == pc + 96 and vm.x[4] == root and vm.x[16] == cur
            else:
                assert at == pc + 68 and vm.x[4] == vm.x[9]
                vm.run(at, pc, limit=2)
    vm.put(root + 24, 0)
    vm.x = caller


def test_layout(k, vm):
    n = SIZE[k] if k < 4 else 1 << k
    ctl = 0xB2000 if k < 4 else 0x100000
    base = LISTS if k < 4 else ENTRIES
    tree = (0x35, 0x24, 0x13, 0, 0, 960 << 9, (960 << 9) + (312 << 28))[k]
    assert frame(k, 2 * n) <= (ctl if k < 4 else base)
    if vm:
        vm.reset()
        vm.x[1] = RETURN
        vm.x[11] = tree
        if k < 4:
            vm.put(ctl, RETURN)
            vm.put(ctl + 8, tree)
        else:
            vm.put(4320, tree)
            vm.put(5120, 3, 1)
            vm.put(5121, 4, 1)
            vm.mem[0x80000:0x100000] = bytes(0x80000)
        vm.run(BEGIN[k], SEEK[k], limit=250000)
        assert vm.x[2] == STATE and vm.x[3] == ctl
        assert vm.x[4] == vm.x[6] == frame(k, 1)
        assert vm.x[7] == vm.x[26] == 0 and vm.x[27] == 131
        assert vm.x[28] == frame(k, 2 * n - 1) and vm.get(ctl + 16, 4) == OFFERS[k]
        assert vm.get(0x2008) == tree
        assert vm.x[5] == 0 and vm.x[10:13] == [8192, 64, 8256]
    starts = {}
    p = base
    for j in range(1, 2 * n):
        a = frame(k, j)
        _, c, m = shape(k, j)
        starts[j] = p
        assert (m > 0) == (j < n)
        assert (c == 0) == (j == 1)
        assert (a ^ 64) == frame(k, j ^ 1)
        if k in (1, 2) and j >= n:
            assert shape(k, j // 2)[2] == 1
        if m:
            assert 0 < m <= 1 << 19 and (m & (m - 1) == 0 or m <= 131)
            # Even the largest product for the residue update fits.
            t = (1 << 64) % m
            assert t * ((1 << 56) - 1) + m - 1 <= MASK
        if vm:
            words = {
                0: p,
                4: p,
                8: p + 32 * c,
                12: m,
                16: frame(k, 2 * j) if m else 0,
                20: frame(k, j // 2),
                24: 0,
                28: 0,
                48: p + 64 * c,
                52: p + 64 * c,
                56: p + 68 * c,
            }
            if not m:
                leaf = index(k, j)
                words[40] = 0x80000 + 72 * leaf if k < 4 else leaf
            if m or k < 4:
                assert vm.get(a + 32) == header(k, j)
            for off, val in words.items():
                assert vm.get(a + off, 4) == val, (k, j, off)
        p += 72 * c
        assert p % 8 == 0 and p <= 0x800000
    assert sorted(index(k, j) for j in range(n, 2 * n)) == list(range(n))
    if k < 4:
        assert 0x80000 + 72 * n <= META
    else:
        assert 0x80000 + 8192 * n <= ctl
    if vm:
        root_cursor(k, vm, starts)
    print("tree", k, "frames", 2 * n - 1, "slots", (p - base) // 72, "end", hex(p))
    return n, starts, tree


def fixture(q):
    # A pure synthetic reply. Every matching label is zero.
    assert 0 <= q < 1 << 512
    return ((128 + q.bit_count() % 3) << 128) + ((q & MASK) << 192)


def project(z, e):
    return z % (1 << e) + ((z >> 128 & MASK) % 131 << e)


def pair(header, tree, x, y):
    return (
        header
        + ((x >> 128) << 40)
        + ((y >> 128) << 41)
        + (tree << 64)
        + ((x & LOW) << 128)
        + ((y & LOW) << 256)
    )


def triple(i):
    return [(72 * i + j + 1) + ((i + j) % 2 << 128) for j in range(3)]


def single_walk(k, vm, n, starts, tree):
    expected = []
    values = {}

    def request(q):
        expected.append(q)
        return fixture(q)

    def ring(r, i, x, y):
        for e in range(7, -1, -1):
            serial = ((e + 1) << 8) + (i << 14) + (r << 26)
            z = request(231 + (tree << 8) + (serial << 64) + (y << 254) + (x << 383))
            x, y = project(z, 121), 0
        return x

    def visit(j):
        if j < n:
            left = visit(j * 2)
            right = visit(j * 2 + 1)
            q = pair(header(k, j), tree, left, right)
            z = request(q)
        elif k < 4:
            i = index(k, j)
            words = triple(i)
            q = header(k, j) + (tree << 64)
            for u, x in enumerate(words):
                q += ((x >> 128) << (40 + u)) + ((x & LOW) << (128 + 128 * u))
                if vm:
                    vm.put(0x80000 + 72 * i + 24 * u, x, 24)
            z = request(q)
            if k in (1, 2):
                z = request(header(k, j) + 2048 + (tree << 64) + (z << 128))
        else:
            i = index(k, j)
            halves = []
            for h in (2 * i, 2 * i + 1):
                quarters = [ring(1, t, 0, 0) for t in (2 * h, 2 * h + 1)]
                halves.append(ring(0, h, *quarters))
            z = request(pair(1280, tree + (i << 48), *halves))
        values[j] = project(z, 119 if j >= n and k in (1, 2) else 120)
        return values[j]

    visit(2)
    visit(3)
    if k >= 4:
        roots = [q for q in expected if q & 4095 == 1280]
        assert sorted((q >> 64) & MASK for q in roots) == [
            tree + (i << 48) for i in range(n)
        ]
    if vm:
        seen = []

        def ask(q):
            assert q == expected[len(seen)], (
                k,
                len(seen),
                hex(q),
                hex(expected[len(seen)]),
            )
            seen.append(q)
            return fixture(q)

        if k == 3:
            vm.run(SEEK[k], RETURN, limit=1200000, reply=ask)
        else:
            menu = Counter()

            def trace(pc, w):
                if 0x6DA8 <= pc < 0x7164 and w == 0x73:
                    menu[pc] += 1
                    assert vm.x[5] == 0 and vm.x[10:13] == [8192, 64, 8256]
                    if pc == 0x6FBC:
                        assert vm.get(8192) & 4095 == 1280
                    else:
                        assert vm.get(8192) == 231 + (tree << 8) and vm.get(8208) == 0

            vm.run(SEEK[k], OFFER[k], limit=1200000, reply=ask, trace=trace)
            if k >= 4:
                assert menu == Counter({0x6FBC: n, 0x70A4: 6 * n, 0x7110: 42 * n})
            else:
                assert not menu
            assert vm.x[11] == tree
            assert vm.x[12] + (vm.x[13] << 64) == values[2]
            assert vm.x[15] + (vm.x[16] << 64) == values[3]
            # Test the call boundary with an accepting return.
            vm.x[10] = 1
            vm.run(vm.x[1], RETURN)
        assert seen == expected and vm.x[10] == 1
        assert vm.x[17:19] == [starts[2], starts[3]]
        for j, y in values.items():
            p = starts[j]
            assert vm.get(frame(k, j) + 4, 4) == p + 32 and vm.get(p, 16) == y
            assert vm.get(p + 24) == 0
            if j < n:
                assert (
                    vm.get(p + 16, 4) == starts[2 * j]
                    and vm.get(p + 20, 4) == starts[2 * j + 1]
                )
            elif k < 4:
                assert vm.get(p + 16, 4) == 0
            else:
                for u in range(2):
                    a = vm.get(p + 16 + 4 * u, 4)
                    assert a == 0x80000 + 8192 * (j - n) + 64 * (20 + 25 * u)
                    for b in range(2):
                        v = vm.get(a + 48 + 4 * b, 4)
                        assert v == 0x80000 + 8192 * (j - n) + 64 * ((2 * u + b) * 5)
                        assert vm.get(v + 48, 4) == 0
    return len(expected)


def resumed(vm, starts, tree, discarded):
    # A real HT3 subtree with a 13-entry parent, two five-entry tips.
    parent = 256
    assert shape(3, parent)[1:] == (13, 1)
    left, right = 2 * parent, 2 * parent + 1
    xs = [1, 1, 3, 4, 5] if discarded is not None else [1, 2, 3, 4, 5]
    ys = [1, 2, 3, 4, 5]
    tags = {left: xs, right: ys}

    def label(a, b):
        if discarded is None:
            return 10 * a + b
        # A new value can duplicate even a discarded, earlier value.
        return {(3, 5): discarded, (5, 1): 43, (5, 3): 52}.get((a, b), 10 * a + b)

    def reply(q):
        if q & 0xF00 == 256:
            leaf = (q >> 16) & 4095
            nonce = q >> 33 & 127
            v = tags[left + leaf][nonce]
        else:
            assert q & MASK == header(3, parent)
            v = label((q >> 192) & MASK, (q >> 320) & MASK)
        return 11 + (v << 64) + ((q & MASK) << 192)

    def checked(p):
        return vm.get(p + 8)

    # Complete in alternating read order. Usable pairs are lexicographic.
    pairs = [
        p
        for t in range(5)
        for p in ([(t, i) for i in range(t)] + [(i, t) for i in range(t + 1)])
    ][:13]
    used = [
        (i, j)
        for i in range(5)
        for j in range(5)
        if xs.count(xs[i]) == ys.count(ys[j]) == 1
    ][:13]
    more = [p for p in used if p not in pairs]
    records = pairs + more
    values = [label(xs[i], ys[j]) for i, j in records]
    freq = Counter(values)
    kept = [records.index(p) for p in used if freq[values[records.index(p)]] == 1]
    if discarded is None:
        # The last pointer is a reuse. The next match would be a miss.
        assert used[-1] == pairs[8] == (2, 2) and (2, 3) not in records
        assert len(more) == 3 and kept == [0, 2, 6, 12, 13, 1, 3, 7, 14, 15, 4, 5, 8]
    else:
        assert len(more) == 7 and kept == [4, 5, 8, 13, 9, 10, 15, 16]
        assert len(set(records)) == len(records) == 20
        # The last two matching pairs would require additional requests.
        assert used[-1] == (4, 2) and not set(records) & {(4, 3), (4, 4)}
        # Entry 12 uses a twin child. At COMPLETE it is itself a singleton.
        assert records[12] == (0, 3) and records[12] not in used
        assert values[:13].count(values[12]) == 1 and values[12] == 14
        assert records[14] == (2, 4) and records[14] in used
        assert values[14] == discarded and freq[discarded] == (
            3 if discarded == 11 else 2
        )
        assert values[11] == values[17] == 43 and values[18] == values[19] == 52
    assert len(set(records)) == len(records)
    for taken in range(14):
        if not vm:
            continue
        for j in (left, right, parent):
            a = frame(3, j)
            vm.put(a + 4, starts[j], 4)
            vm.put(a + 24, 0)
            vm.put(a + 52, vm.get(a + 48, 4), 4)
        vm.x[4] = frame(3, parent)
        vm.x[6] = frame(3, 1)
        vm.x[7] = vm.x[26] = 0
        vm.x[27] = 131
        vm.x[5], vm.x[10], vm.x[11], vm.x[12] = 0, 8192, 64, 8256
        vm.put(8200, tree)
        calls = []
        requested = []
        site = frame(3, parent)

        def ask(q):
            calls.append(q)
            if q & MASK == header(3, parent):
                t = len(requested)
                i, j = records[t]
                assert (
                    vm.x[4] == site and vm.get(site + 4, 4) == starts[parent] + 32 * t
                )
                assert vm.x[17:19] == [starts[left] + 32 * i, starts[right] + 32 * j]
                assert q == pair(
                    header(3, parent), tree, 11 + (xs[i] << 64), 11 + (ys[j] << 64)
                )
                if t >= 13:
                    assert vm.x[7] == 2 and vm.get(site + 52, 4) == (
                        vm.get(site + 48, 4) + 4 * used.index((i, j))
                    )
                if t == 14:
                    assert vm.get(starts[parent] + 32 * 12 + 28, 4) == 0
                if t == 15 and discarded == 14:
                    assert all(
                        vm.get(starts[parent] + 32 * h + 28, 4) == 1 for h in (12, 14)
                    )
                requested.append((i, j))
            else:
                assert q & 4095 == 256
            return reply(q)

        for t in range(taken):
            vm.run(SEEK[3], 0x5A84, reply=ask)
            while vm.x[4] != frame(3, parent):
                vm.run(0x5A84, 0x5A9C)
                vm.run(0x5A9C, 0x5A84, reply=ask)
            assert vm.get(frame(3, parent) + 4, 4) == starts[parent] + 32 * (t + 1)
        # Descending frame order. Stop just after the in-place filter.
        for j in (right, left, parent):
            vm.x[4] = frame(3, j)
            vm.x[7] = 1
            pc = SEEK[3]
            if j == parent:
                # Inspect the complete candidate list on entry to filter.
                vm.run(pc, 0x5D84, reply=ask)
                b = vm.get(site + 48, 4)
                assert vm.get(site + 52, 4) == vm.get(site + 56, 4) == b + 52
                assert [vm.get(b + 4 * i, 4) for i in range(13)] == [
                    starts[parent] + 32 * records.index(p) for p in used
                ]
                assert requested == records and len(calls) == 10 + len(records)
                pc = 0x5D84
            vm.run(pc, 0x5DB8, reply=ask)
            a = frame(3, j)
            assert vm.get(a + 44, 4) == starts[j] + 32 * (13 if j == parent else 5)
            assert vm.get(a + 4, 4) == starts[j] + 32 * (
                len(records) if j == parent else 5
            )
            expected = values if j == parent else tags[j]
            out = (
                kept
                if j == parent
                else [i for i, v in enumerate(expected) if expected.count(v) == 1]
            )
            b = vm.get(a + 48, 4)
            assert vm.get(a + 52, 4) == b + 4 * len(out)
            assert [vm.get(b + 4 * i, 4) for i in range(len(out))] == [
                starts[j] + 32 * i for i in out
            ]
            for i, v in enumerate(expected):
                p = starts[j] + 32 * i
                assert checked(p) == v and vm.get(p) == 11
                assert vm.get(p + 28, 4) == int(expected.count(v) > 1)
                if j == parent:
                    lidx, ridx = records[i]
                    assert vm.get(p + 16, 4) == starts[left] + 32 * lidx
                    assert vm.get(p + 20, 4) == starts[right] + 32 * ridx
                else:
                    assert vm.get(p + 16, 4) == i
        assert (
            requested == records
            and len(calls) == 10 + len(records)
            and vm.x[26] == int(discarded is not None)
        )
    print(
        "discarded value",
        discarded,
        "prefix lengths",
        14,
        "parent entries",
        len(records),
        "reused",
        len(used) - len(more),
        "surviving",
        len(kept),
    )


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
        instruction_sites(vm)
        print("HT3 Seek and STOP, owner ports, menu and chain sites checked")
    total = 0
    for k in range(7):
        n, starts, tree = test_layout(k, vm)
        total += single_walk(k, vm, n, starts, tree)
        if k == 3:
            for discarded in (11, 14, None):
                resumed(vm, starts, tree, discarded)
    print("first-pair traversals", 7, "synthetic replies", total)
    if vm:
        print("root dispatches", 7 * 4 * 2)
        print("instruction checks passed")


if __name__ == "__main__":
    main()
