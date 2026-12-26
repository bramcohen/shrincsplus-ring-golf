"""Exact local checks of the 2,752 signer's leaf and offer computations.

The default mode checks integer formulas. With --image also read
SignImage2752.lean on stdin and compare with its emitted instructions.
All test data are synthetic. No external oracle and no signing keys.
"""

import argparse
from collections import Counter
from functools import cache
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from Uniform2754WorkerThreeSignerSlots import Image, SIZE, CARRY, STATE, MASK
from Uniform2754WorkerThreeUpperCuts import ROWS, slots, schedule
from Uniform2754WorkerThreeSelection import RETURN, project, LOW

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
        vm.run(0x10EC, 0x1154, limit=120000)
    cells = 0
    for l in (0, 3):
        _, w, _, v = ROWS[l]
        for j in range(12):
            p = COUNTS[l] + 8192 * j + 512
            end = (min(v, j * (w - 1)) + 4) & -4 if j else 1
            for t in range(-w, v + 4):
                z = count((w,) * j, t) if t < end else 0
                if t <= v:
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
    for x, target, pad in probes:
        q, r = divmod(x, n)
        est = ((x >> 80) * ((1 << 175) // n)) >> 95
        assert est <= q <= est + 1
        stats["corrected"] += q - est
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
        if vm:
            vm.reset()
            vm.x[1] = RETURN
            vm.x[12:14] = u & MASK, u >> 64
            vm.x[15:17] = v & MASK, v >> 64
            vm.put(STATE + 32, target)
            vm.put(STATE + 40, pad)
            vm.put(4320, PLACE)
            vm.put(4328 + 8 * l, POS[l])
            seen = []

            def answer(key):
                seen.append(key)
                return x + (((1 << 112) - 1) << 144)

            vm.run(OFFER[l], RETURN, reply=answer)
            assert seen == [packet]
            assert vm.x[2] == STATE and vm.x[10] == status and vm.get(STATE + 40) == new
            assert vm.get(STATE + 32) == target
            if d is not None:
                assert [vm.get(DIGITS + 8 * i) for i in range(len(d))] == d
    cases = ("accept", "refuse", "stop", "skip", "corrected")
    assert all(stats[k] > 0 for k in cases)
    print("offer", l, len(probes), *(stats[k] for k in cases))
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
                    vm.run(MADD[samples % 4], RETURN)
                    assert vm.x[25] == q
                    assert sum(vm.x[13 + j] << (64 * j) for j in range(3)) == r
                samples += 1
    assert corrections > 0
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
    vm = Image(sys.stdin.read()) if parser.parse_args().image else None
    if vm:
        print("signer image digests match")
    multiply(vm)
    leaves(vm)
    check_tables(vm)
    total = sum(offers(l, vm) for l in range(4))
    print("offers total", total)
    if vm:
        print("instruction checks passed")


if __name__ == "__main__":
    main()
