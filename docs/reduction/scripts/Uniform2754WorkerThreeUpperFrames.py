"""Check the signer write sites and the registers used by the count decoder.

Use a public source root and a separate directory produced by sign_image_2752.py.
Every executed example uses the local image reader and synthetic inputs.
"""

import argparse
from collections import Counter
from hashlib import sha256
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeSelection as select
import Uniform2754WorkerThreeSignerSlots as slots
import Uniform2754WorkerThreeUpperInputs as upper


def aliases(vm, source):
    text = source.read_bytes()
    assert (
        sha256(text).hexdigest()
        == "cd9dcd3ce652dbe581901b6bb210a1942e85b887c1f967ac065788eceed8f3c6"
    )
    old = text.decode().split("namespace Sign\n", 1)[1]
    code = int(re.search(r"def code := unpack 32 3322 (0x[0-9a-f]+)", old)[1], 16)
    sites = set()
    for a, b, target in (
        (0x2644, 0x268C, 0x151C),
        (0x268C, 0x2804, 0x1564),
        (0x2804, 0x2C70, 0x16DC),
        (0x2C70, 0x2D2C, 0x1460),
        (0x2E00, 0x2E3C, 0x20B0),
        *((0x2D74, 0x2DB8, k + 20) for k in upper.HIT),
    ):
        for pc in range(a, b, 4):
            q = target + pc - a
            assert q not in sites
            expected = (code >> (8 * (pc - 4096))) % 2**32
            assert vm.ops[(q - 4096) // 4] == expected, (hex(q), hex(pc))
            sites.add(q)
    assert len(sites) == 525
    print("relocated words", len(sites))


def inventory(vm):
    """Cover every store and HASH site in each named interval, independent of branches."""
    scanned = set()

    def scan(a, b, bases):
        writes = {}
        hashes = []
        for pc in range(a, b, 4):
            assert pc not in scanned
            scanned.add(pc)
            w = vm.ops[(pc - 4096) // 4]
            op = w & 127
            if op == 115:
                assert w == 0x73
                hashes.append(pc)
            elif op == 35:
                offset = slots.signed(((w >> 7) & 31) + ((w >> 25) << 5), 12)
                width = 1 << ((w >> 12) & 7)
                base = (w >> 15) & 31
                assert (
                    width <= 8
                    and offset % width == 0
                    and 0 <= offset <= bases[base] - width
                ), hex(pc)
                writes[pc] = base, offset, width
            elif op != 99:
                assert op in (3, 19, 51, 55, 103, 111) and (w >> 7) & 31 != 2, hex(pc)
        return writes, hashes

    def tally(a, b, bases, num, nhash):
        sites, hashes = scan(a, b, bases)
        assert (len(sites), len(hashes)) == (num, nhash), (
            hex(a),
            len(sites),
            len(hashes),
        )
        return sites

    # Tree-local bases in control, the active frame, list entries and output pointers.
    init = {3: 20, 4: 64, 10: 64}
    search = {3: 112, 4: 64, 8: 32, 9: 32, 10: 64, 13: 4, 16: 32}
    leaf = {3: 72, 6: 4, 8: 24, 10: 64, 20: 24, 24: 24, 28: 4}
    for l in range(4):
        tree, begin, seek, leaves, madd = (
            upper.TREE[l],
            select.BEGIN[l],
            select.SEEK[l],
            upper.LEAVES[l],
            upper.MADD[l],
        )
        limit = upper.TREE[l + 1] if l < 3 else 0x621C
        tally(tree, begin, {3: 16}, 2, 0)
        tally(begin, seek, init, 15, 0)
        tally(seek, leaves, search, (46, 53, 53, 33)[l], (2, 3, 3, 2)[l])
        tally(leaves, madd, leaf, 38 + 2 * (l % 2), 2)
        tally(madd, limit, {}, 0, 0)
    print("HT instructions", len(scanned), "including 409 stores and 18 HASH sites")

    for l in range(4, 7):
        a, b = select.BEGIN[l], select.SEEK[l]
        end = select.BEGIN[l + 1] if l < 6 else 4096 + 4 * len(vm.ops)
        tally(a, b, init, 59 + 11 * (l - 4), 0)
        tally(b, end, search, 44, 1)
    menu = tally(
        0x6DA8, 0x7164, {2: 176, 7: 20, 10: 64, 20: 16, 22: 64, 30: 24, 31: 56}, 48, 3
    )
    assert [off for base, off, width in menu.values() if base == 2] == list(
        range(88, 176, 8)
    )
    tally(0x69CC, 0x6DA8, {6: 64, 7: 24, 8: 24, 10: 64, 20: 24, 30: 24}, 44, 3)
    tally(0x73B0, 0x744C, {6: 24}, 7, 0)
    print(
        "owner trees 342 stores, 3 HASH sites. Ring, menu and opening 99 stores, 6 HASH sites"
    )

    for a, b in zip(upper.OFFER, (*upper.OFFER[1:], upper.TREE[0])):
        offer = tally(a, b, {10: 64, 2: 48}, 9, 1)
        assert list(offer.values()) == [(10, i, 8) for i in range(0, 64, 8)] + [
            (2, 40, 8)
        ]
    assert tally(0x20B0, 0x20EC, {13: 8}, 1, 0) == {0x20D8: (13, 0, 8)}
    tally(0x151C, 0x1564, {}, 0, 0)
    tally(0x1378, 0x142C, {2: 88, 6: 16}, 9, 0)
    tally(0x1564, 0x16DC, {}, 0, 0)
    decode = tally(0x16DC, 0x1B48, {5: 1071, 31: 64}, 55, 0)
    assert sorted(decode.values()) == [(5, 1024 + i, 1) for i in range(47)] + [
        (31, 8 * i, 8) for i in range(8)
    ]
    print("offer stores 4 x 9, 4 HASH sites, one half-store site, no divide stores")

    carry = [0x203C, 0x1EF4, 0x1D50, 0x1C60]
    path_sites = 0
    for l, (a, b) in enumerate(zip(slots.START, slots.END, strict=True)):
        sites = tally(a, b, {2: 64, 7: 16, 8: 8, 22: 16}, (7, 7, 7, 9, 3, 3, 3)[l], 0)
        path_sites += len(sites)
        expected = [(b - 4, 56)]
        if l < 4:
            expected.insert(0, (carry[l], 32))
        assert [
            (pc, off) for pc, (base, off, _) in sites.items() if base == 2
        ] == expected
        assert [
            (base, off, width) for base, off, width in sites.values() if base == 22
        ] == [(22, 0, 8), (22, 8, 8)]
    assert path_sites == 39
    for a, b in (
        (0x1C78, 0x1C9C),
        (0x1E00, 0x1E24),
        (0x1F64, 0x1F88),
        (0x7164, 0x71A4),
    ):
        assert tally(a, b, {2: 48}, 1, 0) == {a: (2, 40, 8)}
    for a, b in (
        (0x1D68, 0x1E00),
        (0x1F0C, 0x1F64),
        (0x2054, 0x20AC),
        (0x744C, 0x74A4),
    ):
        tally(a, b, {4: 24}, 3, 0)
    for a, b in ((0x7240, 0x725C), (0x72F8, 0x7314), (0x20AC, 0x20B0)):
        tally(a, b, {}, 0, 0)
    expected = set()
    for a, b in (
        (0x1378, 0x142C),
        (0x151C, 0x621C),
        (0x69CC, 0x74A4),
        (0x74C0, 0x8C70),
    ):
        expected.update(range(a, b, 4))
    assert scanned == expected
    print("path stores", path_sites, "plus 4 PAD resets and 12 reveal stores")
    print("distinct instructions scanned", len(scanned))


def addr(l, j, s):
    return upper.COUNTS[l] + 8192 * j + 512 + 8 * s


def counting(vm):
    x = vm.x
    hits = Counter()

    def trace(pc, _):
        if pc == 0x1464:
            assert x[5] == 1 and x[10] in upper.COUNTS
            hits["initial"] += 1
        if pc in (0x14BC, 0x14D0, 0x14E4, 0x14F8):
            w = x[12]
            l = 3 if w == 43 else 0
            j = x[16]
            assert x[11] == 11 and (w, x[13]) == ((43, 397) if l == 3 else (54, 435))
            y = (min(x[13], j * (w - 1)) + 4) & -4
            lane = (pc - 0x14BC) // 20
            s = (x[28] - addr(l, j - 1, 0)) // 8 + lane
            assert 0 <= s < y and s % 4 == lane
            assert x[31] == addr(l, j - 1, y) and x[10] + 8 * lane == addr(l, j, s)
            assert x[28] + 8 * lane == addr(l, j - 1, s)
            assert x[30] + 8 * lane == addr(l, j - 1, s - w)
            assert x[5] == upper.count((w,) * (j - 1), s)
            assert x[6] == upper.count((w,) * (j - 1), s - w)
            assert x[7] == upper.count((w,) * j, s)
            hits["regular"] += 1
        if pc == 0x113C:
            s = 398 - x[6]
            assert (
                0 <= s < 398 and x[3] == addr(3, 11, s) and x[4] == addr(3, 10, s - 42)
            )
            assert x[5] == addr(3, 11, s) + 4096
            assert x[7] == upper.count((42,) + (43,) * 10, s)
            hits["narrow"] += 1

    return hits, trace


def paid_trace(vm):
    """Check the producer of x16, x13 and x12 before the metadata stores."""
    u, v, w, z = (vm.get(4160 + 8 * i) for i in range(4))
    V, W, Z = v >> 14, w >> 2, z >> 1
    c = (V // slots.D) * 33546 + Z // slots.P
    q, token = divmod(c, slots.T)
    assert V < 12896 * slots.D and W < 16773 * slots.P and Z < 33546 * slots.P
    assert q < 5713
    x = (u >> 18 & 127) + 128 * (V % 39)
    y = (u >> 25 & 15) + 16 * (V // 39 % 135)
    point = x + 4992 * (y + 2160 * (q % 29))
    rest = point
    for k, (width, height, multiplicity) in enumerate(
        ((960, 312, 745), (32, 312, 820), (960, 100, 820), (32, 100, 828))
    ):
        size = width * height * multiplicity
        if rest < size:
            break
        rest -= size
    else:
        raise AssertionError(point)
    row, col = divmod(rest // multiplicity, width)
    left, top = 960 * (k % 2), 312 * (k // 2)
    leaves = (u & 511, left + col, u >> 9 & 511, top + row)
    r = vm.x
    stores = None
    steps = iter(
        (
            0x1564,
            0x15D0,
            0x15F0,
            0x1638,
            0x16B8,
            0x16CC,
            0x137C,
            0x13C0,
            0x16DC,
            0x13F8,
            0x1428,
        )
    )
    need = next(steps)

    def trace(pc, w):
        nonlocal stores, need
        if pc == need:
            need = next(steps, None)
            if pc == 0x1564:
                assert r[1] == 0x137C
            elif pc == 0x15D0:
                assert (r[28], r[11]) == (q, token)
            elif pc == 0x15F0:
                assert r[13] == leaves[2]
            elif pc == 0x1638:
                assert r[28] == point
            elif pc == 0x16B8:
                assert (r[28], r[6], r[7], r[16], r[12]) == (
                    rest,
                    multiplicity,
                    width,
                    left,
                    top,
                )
            elif pc in (0x16CC, 0x137C, 0x13C0, 0x16DC):
                assert (r[16], r[13], r[12]) == leaves[1:]
                if pc == 0x16DC:
                    stores = metadata(vm)
            elif pc == 0x13F8:
                assert tuple(vm.get(4328 + 8 * i) for i in range(4)) == leaves
                assert vm.get(4376) == 4 + k % 2 + k // 2
            elif pc == 0x1428:
                assert vm.get(slots.STATE + 48) == k and vm.get(
                    slots.STATE + 56
                ) == slots.field(180)
                vm.stats["profiles", k] += 1
        if stores:
            stores(pc, w)

    def done():
        assert need is None and stores is not None

    return done, trace


def paid_coordinates(vm):
    # The 48 corner and multiplicity examples start at the actual JAL.
    slots.positions(vm)
    assert [vm.stats["profiles", k] for k in range(4)] == [16, 16, 8, 8]
    for q in range(5713):
        hi, lo = divmod(q * slots.T + q * 59 % slots.T, 33546)
        x, y = 173 * q % 4992, 379 * q % 2160
        u = q % 512 | (277 * q % 512 << 9) | ((x % 128) << 18) | ((y % 16) << 25)
        V = hi * slots.D + x // 128 + 39 * (y // 16)
        vm.reset()
        vm.put(4160, u)
        vm.put(4168, V << 14)
        vm.put(4176, 0)
        vm.put(4184, (lo * slots.P) << 1)
        vm.run(0x1378, 0x1B48)
    seen = [vm.stats["profiles", k] for k in range(4)]
    assert sum(seen) == 5713 + 48
    print("coordinate paths by profile", *seen)


def metadata(vm):
    x = vm.x
    low = vm.get(4160) & 511
    leaves = low, x[16], x[13], x[12]
    place = sum(u << bits for u, bits in zip(leaves, (0, 9, 19, 28), strict=True))

    def trace(pc, _):
        if 0x16F0 <= pc <= 0x16FC:
            i = (pc - 0x16F0) // 4
            assert x[31] == 4320 and x[(7, 16, 13, 12)[i]] == leaves[i]
        if pc == 0x1718:
            assert (
                x[7] == place
                and tuple(vm.get(4328 + 8 * j) for j in range(4)) == leaves
            )

    return trace


class ReadRank:
    """Track both seeks through a complete callback, including zero buckets."""

    def __init__(self, l, vm):
        self.x = vm.x
        self.l = l
        self.base = upper.HIT[l] + 20
        self.s = 0
        self.digits = 0
        self.starts = upper.STARTS[l]
        self.left, self.right = upper.halves(l)
        self.total = upper.ROWS[l][-1]
        self.stats = vm.stats
        self.buckets = upper.buckets(l)
        self.hit = False
        self.complete = False
        self.positions = {
            upper.HIT[l],
            self.base + 16,
            self.base + 56,
            0x151C,
            0x20B0,
            0x20C0,
            0x20D8,
            self.starts,
        }

    def visit(self, pc):
        if pc not in self.positions:
            return
        x = self.x
        if pc == upper.HIT[self.l]:
            assert not self.hit
            self.hit = True
            self.rank = x[11] + (x[12] << 64)
            assert self.rank < upper.NX[self.l]
            self.stats["hits"] += 1
        elif pc == self.base + 16:
            i = self.s
            assert x[8] == addr(self.l, 11, i) + 4096 * (self.l == 3)
            assert x[9] == addr(self.l, len(self.right), self.total - i)
            assert x[5] == upper.count(self.left, i)
            assert x[15] == upper.count(self.right, self.total - i)
            assert x[7] + (x[28] << 64) == self.buckets[i]
            assert x[11] + (x[12] << 64) == self.rank
            if self.rank >= self.buckets[i]:
                self.stats["skips"] += 1
                self.stats["equal"] += self.rank == self.buckets[i]
                self.rank -= self.buckets[i]
                self.s += 1
        elif pc == self.base + 56:
            assert self.rank < self.buckets[self.s]
            self.divisor = upper.count(self.right, self.total - self.s)
        elif pc == 0x151C:
            assert x[10] + (x[11] << 64) == self.rank and x[12] == self.divisor
            self.q, self.r = divmod(self.rank, self.divisor)
        elif pc == 0x20B0:
            assert self.digits in (0, 11)
            if self.digits == 0:
                self.widths, self.sum, self.rest = self.left, self.s, self.q
                assert x[19] == self.r
            else:
                assert self.rest == self.sum == 0
                self.widths, self.sum, self.rest = (
                    self.right,
                    self.total - self.s,
                    self.r,
                )
            assert x[14] == len(self.widths) and x[10] == self.rest
            assert x[11] == addr(self.l, x[14], self.sum)
            self.i = 0
        elif pc == 0x20C0:
            i = self.i
            assert i < self.widths[0] and x[14] == len(self.widths)
            assert x[28] == addr(self.l, len(self.widths) - 1, self.sum)
            assert x[11] == x[28] - 8 * i and x[10] == self.rest
            count = upper.count(self.widths[1:], self.sum - i)
            assert x[5] == count
            self.stats["tested"] += 1
            if count <= self.rest:
                self.rest -= count
                self.i += 1
            else:
                self.chosen = i
        elif pc == 0x20D8:
            assert self.i == self.chosen == x[6]
            assert x[13] == upper.DIGITS + 8 * self.digits
            self.digits += 1
            self.widths = self.widths[1:]
            self.sum -= self.i
            self.i = 0
            self.stats["emitted"] += 1
        else:
            assert pc == self.starts and x[1] == select.RETURN
            assert self.sum == self.rest == 0 and self.digits == len(self.left) + len(
                self.right
            )
            self.complete = True


class FramedImage(upper.BankedImage):
    mode = None

    def put(self, p, x, n=8):
        if self.mode is not None:
            self.stats["writes", self.mode] += 1
            if self.mode != "path":
                assert p + n <= slots.STATE + 32 or p >= slots.STATE + 40, (
                    self.mode,
                    hex(p),
                )
            if self.mode != "offer":
                assert p + n <= upper.DIGITS or p >= upper.DIGITS + 22 * 8, (
                    self.mode,
                    hex(p),
                )
            if self.mode == "path":
                assert (
                    p in (slots.STATE + 32, slots.STATE + 56)
                    or slots.field(134) <= p <= slots.field(180) - n
                )
        super().put(p, x, n)

    def run(self, pc, end, *, trace=None, **kwargs):
        assert self.mode is None
        self.mode = "tree"
        rank = None
        if pc in slots.START:
            self.mode = "path"
        elif pc == 0x1378:
            self.mode = "coordinates"
            done, trace = paid_trace(self)
        elif pc == 0x16DC:
            self.mode = "decode"
            trace = metadata(self)
            self.stats["decodes"] += 1
        elif pc == 0x10EC:
            self.mode = "count"
            checks, trace = counting(self)
        elif pc in upper.OFFER:
            self.mode = "offer"
            rank = ReadRank(upper.OFFER.index(pc), self)
            previous = trace

            def trace(where, w):
                rank.visit(where)
                previous(where, w)

        result = super().run(pc, end, trace=trace, **kwargs)
        if rank:
            assert rank.hit == rank.complete
        if self.mode == "coordinates":
            done()
        if self.mode == "count":
            assert checks == Counter(initial=2, regular=5952, narrow=398)
        self.mode = None
        return result


def main():
    if not __debug__:
        raise SystemExit("Enable assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path)
    parser.add_argument("export", type=Path)
    args = parser.parse_args()
    src = args.root / "src"
    vm = FramedImage((src / "SignImage2752.lean").read_text())
    vm.stats = Counter()
    upper.pc_checks(vm, args.export)
    upper.inherited(vm)
    slots.inherited_words(vm)
    aliases(vm, src / "Alias29Images.lean")
    inventory(vm)
    paid_coordinates(vm)
    slots.decoder(vm)
    slots.paths(vm)
    upper.leaves(vm)
    for k in range(7):
        n, starts, tree = select.test_layout(k, vm)
        select.single_walk(k, vm, n, starts, tree)
        if k == 3:
            for discarded in (11, 14, None):
                select.resumed(vm, starts, tree, discarded)
    upper.check_tables(vm)
    assert sum(upper.offers(l, vm) for l in range(4)) == 5062
    assert vm.stats["hits"] == 5062 + 3738 - 70
    for name in ("decodes", "hits", "skips", "equal", "tested", "emitted"):
        print(name, vm.stats[name])
    for name in ("coordinates", "decode", "count", "path", "tree", "offer"):
        print(name, "writes", vm.stats["writes", name])


if __name__ == "__main__":
    main()
