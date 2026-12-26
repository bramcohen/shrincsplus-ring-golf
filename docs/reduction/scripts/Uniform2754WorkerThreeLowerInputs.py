"""Integer checks for the 2,752 signer's lower marks and owner calls.

The optional --image reads SignImage2752.lean on standard input.
All checks use synthetic integers. No real key, oracle or signature.
"""

import argparse
from math import isqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from Uniform2754WorkerThreeRingTrace import CAPS
from Uniform2754WorkerThreeSignerSlots import Image, STATE, MASK, field
from Uniform2754WorkerThreeSelection import LOW, RETURN, pair, project
from Uniform2754WorkerThreeUpperInputs import fixture

COUNT = {4: 616, 5: 274, 6: 211}
BASE = 0x80000
CACHE = 0x44000
STRIDE = 8192
DATA = 0xFFB400
MOD = 2049
BUF = (0xA8000, 0xB8020)
SOURCE = 1234567 + (9876543 << 64) + (1 << 127)


def rank(i):
    w = isqrt(i)
    j = i - w * w
    return (w, j) if j < w else (j - w, w)


def lengths(t):
    a = isqrt(t)
    return a + (t > a * a), a + (t > a * a + a)


def prefix(t):
    left, right = lengths(t)
    return left, right, *lengths(left), *lengths(right)


def check_pairs(vm):
    for i in range(25**2):
        a, b = rank(i)
        assert i == (a * a + b if a > b else b * b + b + a)
        assert max(a, b) < 25
        if vm and i < 616:
            assert vm.get(DATA + 2 * i, 2) == a + 256 * b
    for d, c in COUNT.items():
        halves = [set(), set()]
        fields = [set() for _ in range(4)]
        for i in range(c):
            for side, j in enumerate(rank(i)):
                halves[side].add(j)
                for k, v in enumerate(rank(j)):
                    fields[2 * side + k].add(v)
            for needed, actual in zip(prefix(i + 1), halves + fields, strict=True):
                assert actual == set(range(needed))
        sizes = [len(x) for x in halves + fields]
        assert all(max(x) + 1 == len(x) for x in halves + fields)
        print(
            "profile",
            d,
            c,
            "halves and quarters",
            *sizes,
            "calls per owner at cap",
            c + 8 * sum(sizes),
        )


def record(p, j, i, e, x, y=0, v=0):
    assert 0 <= p < 2**37 and 0 <= j < 46 and 0 <= i < MOD and 0 <= e <= 35
    assert 0 <= x < 2**129 and 0 <= y < 2**129 and 0 <= v < 5
    return (
        231
        + (p << 8)
        + ((e + 1) << 72)
        + (i << 78)
        + (j << 90)
        + (v << 96)
        + (y << 254)
        + (x << 383)
    )


def reply(q):
    # The many possible word-2 values distinguish the two reductions.
    a = fixture(q)
    return (
        (a & LOW)
        + (((a >> 128 & MASK) + 10 * (q.bit_count() % 7)) << 128)
        + ((a >> 192) << 192)
    )


def chain(request, p, j, i, x, y=0, v=0):
    stop = 35 if j == 45 else CAPS[j]
    values = [None] * (stop + 1)
    for e in reversed(range(stop + 1)):
        a = request(record(p, j, i, e, x, y, v))
        if (j, e) == (45, 35):
            x = a & LOW
        elif (j, e) == (45, 34):
            x = a % 2**121 + ((a >> 128 & MASK) % 135 << 121)
        else:
            x = project(a, 121)
        values[e] = x
        v = y = 0
    return values


def sites(o, r):
    for j in range(46):
        b = r >> j & 1
        left = 2 * o
        o = (left + b) % MOD
        yield o, (left + 1 - b) % MOD, b


def sample(d):
    p = (
        379
        + ((967 if d >= 5 else 929) << 9)
        + (509 << 19)
        + ((399 if d == 6 else 302) << 28)
    )
    o = (1 << d) - 1
    r = {4: 0, 5: 0x155555555555, 6: 2**46 - 1}[d]
    extra = {4: 0, 5: 21, 6: 22}[d]
    # Legal individual cuts and total. No alphabet membership is used.
    D = [0] * 46 + [extra]
    for j in [0, 1, 45] + list(range(2, 45)):
        D[j] = min((d - 4) * CAPS[j] // 2 if j in (0, 1, 45) else CAPS[j], 147 - sum(D))
    assert sum(D) == 147
    return p, o, r, D


def compare(vm, start, end, expected):
    t = 0

    def ask(q):
        nonlocal t
        assert q == expected[t], (t, hex(q), hex(expected[t]))
        t += 1
        return reply(q)

    pc = vm.run(start, end, reply=ask, limit=4000000)
    assert t == len(expected)
    return pc


class RingWrites(Image):
    """Check all ordinary stores and HASH replies between ring and owners."""

    depth = None
    count = 0

    def put(self, p, x, n=8):
        if self.depth is not None:
            size = 1 << self.depth
            assert (
                4096 <= p <= 4192 - n
                or 5184 <= p <= 5552 - n
                or 8192 <= p <= 8192 + 24 - n
                or 8192 + 3 * 32 <= p <= 8192 + 46 * 32 + 24 - n
                or BUF[0] <= p <= BUF[1] + MOD * 32 - n
                or field(1) <= p <= field(2) - n
                or field(4) <= p <= field(48) - n
                or CACHE <= p <= CACHE + 8 * size * 32 - n
                or (BASE <= p < BASE + STRIDE * size and p % 64 == 56 and n == 8)
            ), (self.depth, hex(p), n)
            self.count += 1
        super().put(p, x, n)


def rows(d, vm):
    p, o, r, D = sample(d)
    path = list(sites(o, r))
    if vm:
        vm.reset()
        vm.put(16, SOURCE, 16)
        for offset, value in [(4320, p), (4360, r), (4368, o), (4376, d)]:
            vm.put(offset, value)
        vm.mem[5120:5167] = bytes(D)
        vm.mem[BASE : BASE + STRIDE * 2**d] = b"\xff" * (STRIDE * 2**d)
        vm.put(BASE + STRIDE * 2**d + 56, MASK)
        vm.depth, vm.count = d, 0
        vm.run(0x69CC, 0x6A8C)
        for j, (a, b, bit) in enumerate(path):
            z = a + (b << 16) + (bit << 32) + (CAPS[j] << 40) + (D[j] << 48)
            assert vm.get(5184 + 8 * j, 7) == z

    marks = {}
    calls = 0
    source = None
    for j in range(45, 1, -1):
        a, b, _ = path[j]
        expected = []

        def ask(q):
            expected.append(q)
            return reply(q)

        current = []
        for i in range(min(MOD, 2 ** (d + j + 1))):
            if j == 45:
                xs = chain(ask, p, j, i, SOURCE)
            else:
                x, y = [source[(2 * i + t) % MOD] for t in (0, 1)]
                xs = chain(ask, p, j, i, x, y)
            if j == 45 and i == a:
                marks[1] = xs[13 + D[46]]
            if i == b:
                marks[2 + j] = xs[D[j]]
            current.append(xs[0])
        calls += len(expected)
        if j == 45:
            wide = [reply(q) >> 128 & MASK for q in expected[1::36]]
            assert len(wide) == MOD and any(t % 131 != t % 135 for t in wide)
        if vm:
            assert vm.x[9] == j
            vm.run(0x6A8C, 0x6A90)
            pc = compare(vm, 0x6A90, (0x6A8C, 0x6CF8), expected)
            assert pc == (0x6CF8 if j == 2 else 0x6A8C)
            addr = BUF[(45 - j) % 2]
            assert vm.x[19] == addr and vm.x[3] == 131
            assert all(vm.get(addr + 32 * i, 24) == x for i, x in enumerate(current))
            assert vm.get(8192 + 32 * (j + 1), 24) == marks[2 + j]
            assert vm.get(8192, 24) == marks[1]
        source = current

    assert len(source) == 8 * (1 << d) and len(marks) == 45
    assert calls == {4: 780143, 5: 793974, 6: 807293}[d]
    if vm:
        vm.run(0x6CF8, 0x7164)
        vm.depth = None
        endpoints = sum(min(MOD, 1 << (d + j + 1)) for j in range(2, 46))
        expected_writes = (
            2 + 5 * 46 + 7 * calls + 3 * endpoints + 2 * 3 * 45 + 152 * (1 << d)
        )
        assert vm.count == expected_writes
        print("depth", d, "writes in ring", vm.count)
        assert vm.get(4320) == p and vm.get(4376) == d
        assert vm.x[2] == STATE
        assert all(vm.get(field(i), 24) == z for i, z in marks.items())
        assert all(vm.get(CACHE + 32 * i, 24) == z for i, z in enumerate(source))
        stop = BASE + STRIDE * 2**d
        assert all(vm.get(a + 56) == 0 for a in range(BASE, stop, 64))
        assert vm.get(stop + 56) == MASK
    print(
        "depth",
        d,
        "rows",
        44,
        "calls",
        calls,
        "guard cut",
        13 + D[46],
        "marks",
        len(marks),
    )
    return source, marks


def menu(d, source):
    p, o, _, _ = sample(d)
    events = []
    saved = {}

    def ask(q):
        events.append(q)
        return reply(q)

    def quarter(i, v):
        k = 5 * i + v
        h = 4 * o + i
        if k not in saved:
            xs = chain(ask, p, 1, h, *source[2 * h : 2 * h + 2], v)
            saved[k] = xs, v
        return k

    def ptr(k):
        return BASE + STRIDE * o + 64 * k

    def half(b, j):
        k = 20 + 25 * b + j
        if k not in saved:
            l, r = [quarter(2 * b + u, v) for u, v in enumerate(rank(j))]
            x, y = [saved[z][0][0] for z in (l, r)]
            xs = chain(ask, p, 0, 2 * o + b, x, y)
            saved[k] = xs, ptr(l) + (ptr(r) << 32)
        return k

    roots = []
    for i in range(COUNT[d]):
        j = len(events)
        l, r = [half(b, z) for b, z in enumerate(rank(i))]
        x, y = [saved[z][0][0] for z in (l, r)]
        a = ask(pair(1280, p + (o << 48), x, y))
        roots.append((project(a, 120), ptr(l), ptr(r), events[j:]))
        assert len(events) == i + 1 + 8 * sum(prefix(i + 1))
    assert len(events) == COUNT[d] + 8 * len(saved)
    return roots, saved


def check_menus(d, vm, source, marks):
    p, o, _, _ = sample(d)
    base = BASE + o * STRIDE
    roots, saved = menu(d, source)
    calls = sum(len(z[3]) for z in roots)
    assert calls == {4: 1176, 5: 690, 6: 579}[d]
    entries = 0
    opens = 0
    for d0 in range(8):
        for d1 in range(8):
            if vm:
                vm.reset()
                vm.x[26] = 1 << d
                vm.run(0x6D8C, 0x7164)
                vm.put(5120, d0 + 256 * d1, 2)
                vm.put(8200, p)
                # Re-enter after a clear. Vary stale data outside live fields.
                for k in range(70):
                    assert vm.get(base + 64 * k + 56) == 0
                vm.put(STATE + 56, field(144))
            for i, (y, l, rr, expected) in enumerate(roots):
                dst = 0x140000 + 32 * i
                if vm:
                    regs = [MASK - (k * 123 + i) for k in range(32)]
                    regs[0:3] = 0, RETURN, STATE
                    regs[5] = 0
                    regs[8] = dst
                    regs[10:15] = 8192, 64, 8256, 32 * i, o
                    vm.x = regs.copy()
                    compare(vm, 0x6DA8, RETURN, expected)
                    keep = (
                        1,
                        2,
                        3,
                        4,
                        5,
                        6,
                        7,
                        8,
                        9,
                        10,
                        11,
                        12,
                        26,
                        27,
                        28,
                        29,
                        30,
                        31,
                    )
                    assert all(vm.x[k] == regs[k] for k in keep)
                    assert vm.get(8200) == p
                    assert vm.x[15] + (vm.x[16] << 64) == y == vm.get(dst, 16)
                    assert vm.get(dst + 16) == l + (rr << 32)
                entries += 1
            if vm:
                for k in range(70):
                    a = base + 64 * k
                    if k not in saved:
                        assert vm.get(a + 56) == 0
                        continue
                    xs, links = saved[k]
                    assert vm.get(a + 56) == 131 and vm.get(a, 24) == xs[0]
                    assert vm.get(a + 24, 24) == xs[d1 if k < 20 else d0]
                    assert vm.get(a + 48, 4 if k < 20 else 8) == links
                assert all(vm.get(field(i), 24) == z for i, z in marks.items())
            for i in (0, 1, len(roots) // 2, len(roots) - 1):
                for b in range(4):
                    # Independent arithmetic for the opposite marks and chosen nonce.
                    s, t = b % 2, b // 2
                    h = rank(i)
                    q = rank(h[s])
                    opposite0 = saved[20 + 25 * (1 - s) + h[1 - s]][0][d0]
                    opposite1 = saved[5 * (2 * s + 1 - t) + q[1 - t]][0][d1]
                    if vm:
                        vm.x[17] = 0x140000 + 32 * i
                        vm.x[22] = field(144)
                        vm.put(5188, s, 1)
                        vm.put(5196, t, 1)
                        vm.run(0x73B4, 0x744C)
                        assert vm.get(field(2), 24) == opposite0
                        assert vm.get(field(3), 24) == opposite1
                        assert vm.get(field(138)) == q[t]
                    opens += 1
    print(
        "depth",
        d,
        "calls per full menu",
        calls,
        "cut pairs",
        64,
        "root returns",
        entries,
        "openings",
        opens,
    )


def replay(d, source, marks):
    # Reconstruct the genuine path with the cut-specific verifier recurrence.
    p, o, r, D = sample(d)
    path = list(sites(o, r))
    roots, saved = menu(d, source)
    counted = 0

    def step(j, i, e, x, y=0, v=0):
        nonlocal counted
        counted += 1
        z = reply(record(p, j, i, e, x, y, v))
        radix = 135 if j == 45 and e == 34 else 131
        return z % 2**121 + (z // 2**128 % 2**64 % radix) * 2**121

    def resume(j, i, cut, x):
        for e in range(cut - 1, -1, -1):
            x = step(j, i, e, x)
        return x

    def ordered(j, x, y):
        return (y, x) if path[j][2] else (x, y)

    for j in range(45, 1, -1):
        a, b, _ = path[j]
        if j == 45:
            u = marks[1]
            cap = 13 + D[46]
        else:
            cap = CAPS[j]
            u = step(j, a, cap, *prev)
        prev = ordered(j, resume(j, a, cap, u), resume(j, b, D[j], marks[2 + j]))
    lower = counted
    t = path[1][0]
    assert list(prev) == source[2 * t : 2 * t + 2]
    first = r % 2
    second = r // 2 % 2
    for i, (wanted, left, right, trace) in enumerate(roots):
        counted = lower
        a, b, _ = path[1]
        h = rank(i)
        q = rank(h[first])
        x = step(1, a, 7, *prev, q[second])
        y = saved[5 * (2 * first + 1 - second) + q[1 - second]][0][D[1]]
        pieces = ordered(1, resume(1, a, 7, x), resume(1, b, D[1], y))
        a, b, _ = path[0]
        x = step(0, a, 7, *pieces)
        y = saved[20 + 25 * (1 - first) + h[1 - first]][0][D[0]]
        ends = ordered(0, resume(0, a, 7, x), resume(0, b, D[0], y))
        assert counted == 544
        assert ends == tuple(
            saved[(j - BASE - o * STRIDE) // 64][0][0] for j in (left, right)
        )
        node = pair(1280, p + (o << 48), *ends)
        assert node == trace[-1] and project(reply(node), 120) == wanted
    print("depth", d, "paths", len(roots), "ring calls each", counted)


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    opt = argparse.ArgumentParser(description=__doc__)
    opt.add_argument(
        "--image",
        action="store_true",
        help="also check emitted instructions from stdin",
    )
    vm = RingWrites(sys.stdin.read()) if opt.parse_args().image else None
    if vm:
        print("signer image digests match")
    check_pairs(vm)
    for d in COUNT:
        source, marks = rows(d, vm)
        check_menus(d, vm, source, marks)
        replay(d, source, marks)
    if vm:
        print("instruction checks passed")


if __name__ == "__main__":
    main()
