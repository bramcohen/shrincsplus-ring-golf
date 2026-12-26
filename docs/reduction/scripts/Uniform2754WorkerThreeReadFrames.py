"""Instruction, memory and rank checks for the 2,752-byte verifier up to PC 6496.

The input is a public export directory. Optional --pins compares both Git
revisions in a local checkout. Only synthetic replies and buffers are used.
"""

import argparse
from collections import Counter
from math import prod
from pathlib import Path
import re
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from Uniform2754WorkerThreeBytes import T, check_digits, groups
from Uniform2754WorkerThreeRingImage import BASE, Verifier, model, reply
from Uniform2754WorkerThreeRingTrace import CAPS, imm, ld, lui, sd
from Uniform2754WorkerThreeSignerSlots import D, P, MASK, Image
from Uniform2754WorkerThreeVerifierPrice import records

OLD = "99cd7236450b45383ed40e8c3a66927019e899d1"
NEW = "a37ff80d8f24f108da3adcf070232593c1848c4c"
ALPHABETS = (
    ("top", 255, 7, 8),
    ("second", 255, 6, 9),
    ("middle", 1445, 8, 12),
    ("last", 2025, 7, 12),
    ("guard", 255, 13, 22),
)
RADICES = (255, 255) + (1445,) * 6 + (2025,) * 3 + (255,)
TABLES = (0, 1) + (2,) * 6 + (3,) * 3 + (4,)
RECTANGLES = ((960, 312, 745), (32, 312, 820), (960, 100, 820), (32, 100, 828))
L = 1 << (2549 * 8)


def pins(root):
    def git(*args):
        return subprocess.check_output(["git", "-C", str(root), *args])

    def listing(rev):
        entries = git("ls-tree", "-rz", rev, "--", "src").split(b"\0")
        assert entries.pop() == b""
        return dict(tuple(reversed(e.split(b"\t", 1))) for e in entries)

    old, new = listing(OLD), listing(NEW)
    assert len(old) == 17520 and len(new) == 17527 and old.items() <= new.items()
    print("identical src entries", len(old), "added", len(new) - len(old))
    for name in (
        "VerifierImage2752",
        "VerifierImageCode",
        "VerifierImageData",
        "Alias29Images",
    ):
        print(name, old[f"src/{name}.lean".encode()].split()[-1].decode())
    return git("show", OLD + ":src/Alias29Alphabet.lean").decode()


def alphabet(vm, src):
    tables = []
    offset = BASE
    for name, n, bound, total in ALPHABETS:
        if src:
            number = int(
                re.search(rf"(?m)^def {name} : Nat := (0x[0-9a-fA-F]+)$", src)[1], 16
            )
            assert vm.get(offset, 2 * n) == number
        table = []
        for i in range(n):
            x = vm.get(offset + 2 * i, 2)
            v = tuple(x >> (4 * j) & 15 for j in range(4))
            if name == "guard":
                v = (v[0], v[1], x >> 8)
                assert v[0] <= 11 and v[1] <= 13 and v[2] <= 22
            else:
                assert max(v) <= bound
            assert sum(v) == total
            table.append(v)
        tables.append(table)
        offset += 2 * n
    assert offset == BASE + 8470 and vm.get(BASE + 0x2200) == P
    print(
        "alphabet halfwords",
        sum(map(len, tables)),
        "guard maxima",
        *(max(col) for col in zip(*tables[-1])),
    )
    return tables


def inventory(vm):
    """Match the full ringDigits listing, every store site, and the three ECALLs."""

    def op(pc):
        return vm.ops[(pc - 4096) // 4]

    expected = []

    def append(a, b, words):
        assert len(words) * 4 == b - a
        expected.extend(words)
        if b == 0x15EC or b == 0x18D4:
            expected.append(lui(17, BASE + (4096 if b == 0x18D4 else 0)))
        elif b == 0x1678:
            expected.append(lui(17, BASE + 8192))
        elif b == 0x16BC:
            expected.extend((lui(6, BASE + 8192), imm(6, 6, 512), ld(6, 6, 0)))
        elif b == 0x16F8:
            expected.append(lui(17, BASE))
        return len(words)

    assert check_digits(append) == 275
    assert expected == [op(pc) for pc in range(4728, 5856, 4)]
    writes = {pc: op(pc) for pc in range(4096, 6496, 4) if op(pc) & 127 == 35}
    assert [pc for pc in range(4096, 6496, 4) if op(pc) & 127 == 115] == [
        4220,
        4380,
        6492,
    ]
    assert all(op(pc) == 0x73 for pc in (4220, 4380, 6492))

    # PC -> (width, minimum destination, exclusive end) for runtime checks.
    bounds = {}

    def take(pc, insn, lo, hi):
        assert writes.pop(pc) == insn, pc
        bounds[pc] = (1 << (insn >> 12 & 7), lo, hi)

    for i, (pc, reg) in enumerate(
        zip(
            (4168, 4172, 4176, 4184, 4192, 4200, 4208, 4212),
            (5, 8, 9, 5, 5, 5, 5, 0),
            strict=True,
        )
    ):
        take(pc, sd(reg, 10, 8 * i), 4096 + 8 * i, 4104 + 8 * i)
    take(4388, sd(17, 5, 288), 4384, 4392)
    for pc in (4572, 4624, 4676, 4724):
        take(pc, sd(8, 5, 296), 4392, 4400)
    for pc, reg, i in (
        (4748, 7, 1),
        (4752, 16, 2),
        (4756, 13, 3),
        (4760, 12, 4),
        (4788, 7, 0),
        (4812, 7, 7),
        (4836, 28, 6),
        (4888, 6, 5),
    ):
        take(pc, sd(reg, 31, 8 * i), 4320 + 8 * i, 4328 + 8 * i)
    for pc, i in zip(
        sorted(p for p in writes if p < 5856),
        (*range(8), 44, 45, 46, *range(8, 44)),
        strict=True,
    ):
        take(pc, sd(28, 5, 1024 + i, 0), 5120 + i, 5121 + i)
    take(5892, sd(8, 6, 0, 0), 0x6000, 0x6000 + 203)
    take(5908, sd(0, 6, 0, 0), 0x6000 + 203, 0x6000 + 204)
    for start, base, n in ((5936, 0x2000, 143), (6224, 0x5000, 36)):
        take(start + 36, sd(18, 16, 0, 2), 0x6000, 0x6000 + 204)
        for i, r in enumerate((23, 24, 25, 22)):
            take(start + 228 + 4 * i, sd(r, 13, 8 * i), base, base + 32 * n)
    assert not writes and len(bounds) == 80
    print(
        "static instructions",
        600,
        "ringDigits words",
        len(expected),
        "stores",
        len(bounds),
    )
    bounds[4220] = (32, 4160, 4192)
    return bounds


def flatten(indices, radices):
    x = 0
    for i, r in reversed(list(zip(indices, radices, strict=True))):
        assert 0 <= i < r
        x = i + r * x
    return x


def pack_answer(raw, V, W, Z):
    u = raw & MASK
    v = V << 14 | (raw >> 64 & 16383)
    w = W << 2 | (raw >> 78 & 3)
    z = Z << 1 | raw >> 80
    return flatten((u, v, w, z), [1 << 64] * 4)


def sample(i, point, inds):
    """Supply the 12 rank components in logical order, guard last."""
    q, yx = divmod(point, 2160 * 4992)
    y, x = divmod(yx, 4992)
    assert 0 <= q < 29
    q += 29 * (i % 197)
    hi, lo = divmod(q * T + (T - 1 - i % T), 33546)
    raw = flatten(
        (i % 512, i * 17 % 512, x % 128, y % 16, i % 64, i**6 % 2**46),
        (512, 512, 128, 16, 64, 2**46),
    )
    t, s, *mid, g = inds
    S = flatten(mid, RADICES[2:-1])
    top = t + 255 * (s + 255 * g)
    V = hi * D + x // 128 + 39 * (y // 16 + 135 * top)
    W = (16772 if i & 1 else 0) * P + S % P
    Z = lo * P + S // P
    return pack_answer(raw, V, W, Z)


def layout(a):
    # Extract the payload. Apply the low, top and rank equivalences by Euclidean division.
    u, v, w, z = (a >> (64 * j) & MASK for j in range(4))
    V, W, Z = v >> 14, w >> 2, z >> 1
    raw = u + ((v % 2**14) << 64) + ((w % 4) << 78) + ((z % 2) << 80)
    i, rem = divmod(V, D)
    j, s = divmod(W, P)
    k, t = divmod(Z, P)
    q, token = divmod(i * 33546 + k, T)
    if i >= 12896 or j >= 16773 or k >= 33546 or q >= 5713:
        return None
    r, h = divmod(rem, 39)
    r, v0 = divmod(r, 135)
    r, top = divmod(r, 255)
    guard, second = divmod(r, 255)
    rank = flatten((top, second, s, t, guard), (255, 255, P, P, 255))
    inds = []
    for base in RADICES:
        rank, digit = divmod(rank, base)
        inds.append(digit)
    assert not rank
    lf0, lf2 = raw % 512, raw // 512 % 512
    x = raw // 2**18 % 128 + 128 * h
    y = raw // 2**25 % 16 + 16 * v0
    cell = x + 4992 * (y + 2160 * (q % 29))
    for profile, (width, height, n) in enumerate(RECTANGLES):
        if cell < width * height * n:
            break
        cell -= width * height * n
    else:
        raise AssertionError(cell)
    row, col = divmod(cell // n, width)
    lf1 = col + 960 * (profile % 2)
    lf3 = row + 312 * (profile // 2)
    p = flatten((lf0, lf1, lf2, lf3), (512, 1024, 512, 512))
    d = 4 + profile % 2 + profile // 2
    return (
        p,
        lf0,
        lf1,
        lf2,
        lf3,
        raw >> 35,
        (raw >> 29) % 2**d,
        d,
        token,
        profile,
    ), tuple(inds)


class Reader(Verifier):
    here = None

    def put(self, p, x, n=8):
        if self.here is not None:
            size, lo, hi = self.bounds[self.here]
            assert n == size and lo <= p <= hi - size, (self.here, p, n)
            self.visits[self.here] += 1
        Image.put(self, p, x, n)

    def visit(self, pc, w):
        self.here = pc
        if 4728 <= pc < 5856 and (w & 0x707F) == 0x5003:
            assert w >> 15 & 31 == 7 and w >> 20 in (0, 510)
            self.loads.append(self.x[7] + (w >> 20))

    def execute(self, a, b, tables, *, full):
        m = (a * 65537 + 19) % 2**256
        self.x = [0] * 32
        self.loads = []
        self.mem[4096:0x6100] = b"\xa5" * (0x6100 - 4096)
        self.put(48, m, 32)
        self.put(80, b, 2752)
        calls = []

        def answer(q):
            calls.append(q)
            return a

        target = 6496 if full else 5856
        stop = self.run(
            4096, (4380, 6492, target), trace=self.visit, reply=answer, limit=150000
        )
        self.here = None
        assert calls == [3 + ((b % 2**92) << 64) + (m << 192)]
        assert self.get(80, 2752) == b and self.get(4160, 32) == a
        expect = layout(a)
        if expect is None:
            assert stop == 4380 and not self.loads
            return stop, None
        meta, inds = expect
        # Compare addresses as well as values. Alphabet entries may repeat.
        offsets = (0, 510, 1020, 3910, 7960)
        addresses = [
            BASE + offsets[t] + 2 * j for t, j in zip(TABLES, inds, strict=True)
        ]
        assert self.loads == addresses[:2] + addresses[-1:] + addresses[2:-1]
        assert tuple(self.get(4320 + 8 * i) for i in range(10)) == meta
        cuts = [x for j, i in zip(TABLES, inds, strict=True) for x in tables[j][i]]
        assert len(cuts) == 47 and sum(cuts) == 147
        assert all(x <= c for x, c in zip(cuts, CAPS + [22], strict=True))
        assert list(self.mem[5120:5167]) == cuts
        if not full:
            assert stop == 5856
            return stop, inds
        d, profile = meta[7], meta[9]
        hi, low = divmod(b, L)
        fields = [b % 2**92]
        for i, (r, p, w, modulus) in enumerate(records(profile)):
            ptr = 0x2000 + 32 * i if i < 143 else 0x5000 + 32 * (i - 143)
            hi, h = divmod(hi, r)
            fields.append((low >> p) % 2**w + h * 2**w)
            assert self.get(ptr, 24) == fields[i + 1]
            assert self.get(ptr + 24) == modulus
        assert self.get(0x6000, 204) == hi
        assert stop == (6492 if hi else 6496)
        assert [self.get(0x5000 + 32 * j + 24) for j in range(d)] == [256] + [16] * (
            d - 4
        ) + [512, 512, 128]
        mods = groups(profile)[0]
        assert len(mods) == d
        if not hi:
            # Continue on exactly this state, without replacing an input or register.
            p, route, o = meta[0], meta[5], meta[6]
            _, expected, _ = model(
                p,
                o,
                route,
                fields[1:48],
                fields[138],
                cuts,
                mods,
                fields[144 : 144 + d],
            )
            asked = []

            def compare(q):
                assert q == expected[len(asked)]
                asked.append(q)
                return reply(q)

            self.run(6496, 8284, reply=compare)
            assert asked == expected and self.get(4400) == 0x5000 + 32 * d
            assert tuple(self.get(4320 + 8 * i) for i in range(10)) == meta
            assert list(self.mem[5120:5167]) == cuts
            self.ring_queries += len(asked)
        return stop, inds


def check(vm, tables):
    vm.ring_queries = 0
    vm.visits = Counter()
    vm.bounds = inventory(vm)
    seen = [set() for _ in RADICES]
    points = sum(w * h * r for w, h, r in RECTANGLES)
    for i in range(2025):
        want = tuple((i + 137 * j) % r for j, r in enumerate(RADICES))
        a = sample(i, i * 154451 % points, want)
        _, digits = vm.execute(a, (i + 2) ** 29, tables, full=False)
        assert digits == want
        for found, index in zip(seen, digits, strict=True):
            found.add(index)
    assert all(found == set(range(r)) for found, r in zip(seen, RADICES, strict=True))
    print("rank positions and indices", sum(map(len, seen)))

    # Equality at each cutoff. The first limb test also implies combined rejection.
    h, lo = divmod(5713 * T, 33546)
    for v, w, z in (
        (12896 * D, 0, 0),
        (0, 16773 * P, 0),
        (0, 0, 33546 * P),
        (h * D, 0, lo * P),
    ):
        assert vm.execute(pack_answer(0, v, w, z), 0, tables, full=True) == (4380, None)
    print("digest exits", 4)

    start = 0
    stops = Counter()
    for k, (w, h, r) in enumerate(RECTANGLES):
        end = start + w * h * r
        bound = L * prod(t[0] for t in records(k))
        for point in (start, start + r - 1, end - r, end - 1):
            inds = tuple((point + j) % radix for j, radix in enumerate(RADICES))
            a = sample(point, point, inds)
            assert layout(a)[0][-1] == k
            for b in (0, L - 1, L, bound - 1, bound, bound + 1, 2**22016 - 1):
                stop, actual = vm.execute(a, b, tables, full=True)
                assert actual == inds and stop == (6496 if b < bound else 6492)
                stops[stop] += 1
        start = end
    assert start == points
    assert set(vm.visits) == set(vm.bounds)
    assert vm.ring_queries == 64 * 550
    print("continued queries through first draw", vm.ring_queries)
    print("unpack exits", stops[6496], "at ring", stops[6492], "at rejection")
    print(
        "executed write sites",
        len(vm.visits),
        "writes including replies",
        vm.visits.total(),
    )


def main():
    if not __debug__:
        raise SystemExit("Enable assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("export", type=Path)
    parser.add_argument(
        "--pins", type=Path, help="repository root with both pinned commits"
    )
    args = parser.parse_args()
    src = pins(args.pins) if args.pins else None
    vm = Reader(args.export)
    check(vm, alphabet(vm, src))


if __name__ == "__main__":
    main()
