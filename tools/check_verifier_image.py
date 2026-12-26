#!/usr/bin/env python3
"""Compare RV64 HASH packets with a direct integer implementation.

The driver uses the fixed 2,752-byte input layout. SHA-256 is only the
deterministic answer function for this executable check. The reference
reads the public Uniform12 alphabets directly, recomputes the suffix
counts, and never inspects the compiled instruction or data bytes.
"""

import argparse
import hashlib
import json
import re
import struct
import subprocess
import tempfile
from functools import cache
from pathlib import Path
from random import Random

from check_hypertree_2752 import HITS, SUMS, visits

MASK = (1 << 64) - 1
NODE = (1 << 128) - 1
LOW = (1 << 120) - 1
MERKLE = 131 << 120
T = 75723
CARRY = (54398, 55563, 55713, 55304)
MESSAGE = bytes(range(32, 64))


class Reject(Exception):
    pass


@cache
def alphabet(name):
    source = Path(__file__).resolve().parents[1] / "src" / "Alias29Alphabet.lean"
    match = re.search(rf"def {name} : Nat := (0x[0-9a-fA-F]+)", source.read_text())
    return int(match[1], 16)


def digest(a):
    u, v, w, z = struct.unpack("<4Q", a.to_bytes(32, "little"))
    raw = u + (v % 16384 << 64) + (w % 4 << 78) + (z % 2 << 80)
    base, p = 39 * 135 * 255**3, 255**6
    i, upper = divmod(v >> 14, base)
    j, s = divmod(w >> 2, p)
    k, t = divmod(z >> 1, p)
    combined = i * 33546 + k
    if i >= 12896 or j >= 16773 or k >= 33546 or combined >= 5713 * T:
        raise Reject("digest")
    q, token = divmod(combined, T)
    x = ((raw >> 18) & 127) + 128 * (upper % 39)
    y = ((raw >> 25) & 15) + 16 * (upper // 39 % 135)
    index = x + 4992 * (y + 2160 * (q % 29))
    boxes = [(0, 960, 0, 312, 745), (960, 32, 0, 312, 820),
             (0, 960, 312, 100, 820), (960, 32, 312, 100, 828)]
    for profile, (c, width, r, height, mass) in enumerate(boxes):
        if index < width * height * mass:
            cell = index // mass
            loc = [raw & 511, c + cell % width, (raw >> 9) & 511, r + cell // width]
            return loc, profile, token, raw, upper // 5265, s + p * t
        index -= width * height * mass
    raise AssertionError("unreachable rectangle")


def digits(v, ranks):
    def symbol(name, index):
        word = alphabet(name) >> (16 * index)
        return [(word >> (4*i)) & 15 for i in range(4)]

    out = symbol("top", v % 255) + symbol("second", v // 255 % 255)
    for name, radix in [("middle", 1445)]*6 + [("last", 2025)]*3:
        ranks, code = divmod(ranks, radix)
        out += symbol(name, code)
    a, b, c, d = symbol("guard", v // 255**2)
    out += [a, b, c + 16*d]
    assert len(out) == 47 and sum(out) == 147 and ranks == 0
    return out


def profiles(k):
    a, b = k % 2, k // 2
    return [[256] + [16, 16, 512, 512, 128][2-a-b:],
            [16, 16, 32, 128, 128, 512, 512, 124],
            [1] + [16, 17, 32, 131, 256, 512, 512, 78][a:],
            [8, 32, 32, 120, 128, 512, 512, 90],
            [1] + [16, 16, 32, 56, 128, 256][b:]]


def layout(profile):
    fields = [(92, 1), (121, 135)] + [(121, 131)]*131 + [(120, 262)]
    fields += [(0, n) for n in (8, 3, 8, 5, 5)]
    fields += [(62, 190214365), (101, 1263), (100, 1237), (100, 1233), (101, 1242)]
    for row in profiles(profile):
        for m in row:
            fields.append((104, 65537 if m == 131 else ((131 << 16) + m - 1)//m))
    assert len(fields) == 180 and sum(w for w, _ in fields) == 20392
    return fields


def unpack(sig, profile):
    low = int.from_bytes(sig[:2549], "little")
    high = int.from_bytes(sig[2549:], "little")
    result = []
    for w, r in layout(profile):
        low, a = divmod(low, 1 << w)
        high, b = divmod(high, r)
        result.append(a + (b << w))
    if high:
        raise Reject("noncanonical")
    return result


@cache
def count(widths, total):
    if not widths:
        return int(total == 0)
    if total < 0 or total >= sum(widths):
        return 0
    return sum(count(widths[1:], total-i) for i in range(widths[0]))


def half(widths, total, rank):
    out = []
    for i, width in enumerate(widths):
        for d in range(width):
            n = count(widths[i+1:], total-d)
            if rank < n:
                total -= d
                out.append(d)
                break
            rank -= n
    assert total == rank == 0 and len(out) == len(widths)
    return out


def unrank(layer, answer):
    width = [54, 43, 54, 43][layer]
    widths = (width-int(layer == 3),) + (width,)*(20 + layer%2)
    target = SUMS[layer]
    left, right = widths[:11], widths[11:]
    sizes = [(count(left, i), count(right, target-i)) for i in range(target+1)]
    q, rank = divmod(answer % (1 << 144), sum(a*b for a, b in sizes))
    if q >= HITS * CARRY[layer]:
        raise Reject("draw")
    for i, (a, b) in enumerate(sizes):
        if rank < a*b:
            ds = half(left, i, rank//b) + half(right, target-i, rank%b)
            return q % CARRY[layer], widths, ds
        rank -= a*b
    raise AssertionError("invalid rank")


def node(a, w=120, radix=131):
    return a % (1 << w) + (((a >> 128) & MASK) % radix << w)


def order(i, a, b):
    return (b, a) if i%2 else (a, b)


def sibling(x, m, q):
    if m & (m-1):
        low, digit = divmod(q, 131)
        value = m*low + (x & LOW) % m
        if value > LOW:
            raise Reject("path")
        return value + (digit << 120)
    return m*q + x % m


class Model:
    def __init__(self):
        self.log = []
        self.result = None
        self.profile = None

    def ask(self, request):
        data = request.to_bytes(64, "little")
        result = hashlib.sha256(data).digest()
        self.log.append((data.hex(), result.hex()))
        return int.from_bytes(result, "little")

    def nodes(self, header, tree, values):
        packet = header + (tree << 64)
        for j, x in enumerate(values):
            packet += ((x >> 128) << (40+j)) + ((x & NODE) << (128+128*j))
        return self.ask(packet)

    def owner(self, d, raw, height, pos, fields):
        owner = (raw >> 29) % (1 << height)
        site = owner
        route = []
        for j in range(46):
            bit = (raw >> (35+j)) & 1
            site = (2*site + bit) % 2049
            route.append((site, (site + 1 - 2*bit) % 2049, bit))
        caps = [7]*4 + [6]*4 + [8]*24 + [7]*12 + [11, 13]

        def call(i, e, x, y=0, nonce=0):
            serial = (nonce << 32) + (j << 26) + (i << 14) + ((e+1) << 8)
            answer = self.ask(231 + (pos << 8) + (serial << 64) + (y << 254) + (x << 383))
            return node(answer, 121, 135 if j == 45 and e == 33 else 131)

        for j in reversed(range(46)):
            i, other, bit = route[j]
            if j == 45:
                x, n = fields[1], 13+d[46]
            else:
                x, n = call(i, caps[j], *pair, fields[138] if j == 1 else 0), caps[j]
            for e in reversed(range(n)):
                x = call(i, e, x)
            y = fields[2+j]
            for e in reversed(range(d[j])):
                y = call(other, e, y)
            pair = order(bit, x, y)
        assert len(self.log) == 545
        return owner, node(self.nodes(5 << 8, pos + (owner << 48), pair))

    def leaf(self, l, tree, lf, widths, ds, fields):
        plain = len(ds)-9
        pairs = (plain+1)//2
        used = set()
        ends = []
        address = (l << 12) + (lf << 16)
        first = [48, 69, 91, 112][l]
        for i, (width, d) in enumerate(zip(widths, ds)):
            x = fields[first+i]
            for step in range(width-1-d, width-1):
                args = [x]
                if i >= plain:
                    p = visits(pairs, i-plain, width-2-step)
                    used.add(p)
                    table = ends[:plain] + [0]*(plain%2) + ends[plain:]
                    args += table[2*p:2*p+2]
                    assert len(args) == 3
                x = node(self.nodes(address + (i << 28) + (step << 33), tree, args), 121)
            ends.append(x)
        assert used == set(range(pairs+3))
        header = address + 256 + (fields[134+l] << 33)
        answer = self.nodes(header, tree, ends[-3:])
        if l in (1, 2):
            answer = self.ask(header + 2048 + (tree << 64) + (answer << 128))
        return node(answer, 119 if l in (1, 2) else 120)

    def run(self, msg, sig, pk):
        salt = int.from_bytes(sig[:12], "little") % (1 << 92)
        ans = self.ask(3 + (salt << 64) + (int.from_bytes(msg, "little") << 192))
        loc, k, token, raw, v, ranks = digest(ans)
        self.profile = k
        f = unpack(sig, k)
        path = iter(f[144:])
        groups = profiles(k)
        pos = sum(x << bit for x, bit in zip(loc, (0, 9, 19, 28)))
        i, x = self.owner(digits(v, ranks), raw, len(groups[0]), pos, f)
        for j, m in enumerate(groups[0]):
            pair = order(i, x, sibling(x, m, next(path)))
            i >>= 1
            if j+1 < len(groups[0]):
                x = node(self.nodes((6 << 8) + (i << 16) + (j << 28), pos, pair))
        for l, lf in enumerate(loc):
            tree = pos >> [9, 19, 28, 37][l]
            a = self.nodes(4 + (l << 8) + (lf << 12), tree, pair)
            carry, widths, ds = unrank(l, a)
            y = f[140+l]*CARRY[l] + carry
            if y >= MERKLE >> int(l in (1, 2)):
                raise Reject("leaf")
            pairs = (len(ds)-8)//2
            if {visits(pairs, j, t) for j, d in enumerate(ds[-9:]) for t in range(d)} != set(range(pairs+3)):
                raise Reject("coverage")
            x = self.leaf(l, tree, lf, widths, ds, f)
            deep = [512, 960, 512, 312][l]
            depth = int(lf >= deep)
            i = lf - depth*(deep//2)
            for m in groups[l+1]:
                pair = order(i, x, y)
                i >>= 1
                header = (2 << 8) + (l << 12) + (i << 16) + (depth << 28)
                x = node(self.nodes(header, tree, pair))
                depth += 1
                y = sibling(x, m, next(path))
            pair = order(i, x, y)
            if l == 3:
                i >>= 1
                x = node(self.nodes((2 << 8) + (l << 12) + (i << 16) + (depth << 28), tree, pair))
        assert next(path, None) is None and i < 2
        residue = (pk - (x >> 19)) % 5
        y = (((f[139]*T + token)*5 + residue) << 19) + x % (1 << 19)
        if y >= MERKLE:
            raise Reject("top")
        pair = order(i, x, y)
        a = self.nodes(0x80003200, 0, pair)
        for j in range(2):
            a = self.ask(0x80003a00 + (j << 33) + (a << 128))
        self.result = 5 * (a % ((1 << 128)//5)) + sum(v >> 19 for v in pair) % 5
        return self.result == pk


def generated_fields(rng, profile, salt):
    # Give the model nonzero data at every boundary and leave room for
    # any matching residue in the last group.
    f = [salt, rng.randrange(135 << 121)]
    f += [rng.randrange(131 << 121) for _ in range(132)]
    f += [7, 2, 7, 4, 4, rng.randrange(MERKLE // (5*T << 19))]
    for i, m in enumerate(CARRY):
        f.append(rng.randrange((MERKLE >> int(i in (1, 2))) // m))
    for row in profiles(profile):
        for m in row:
            if m & (m-1):
                f.append(131*rng.randrange((1 << 120)//m) + rng.randrange(131))
            else:
                f.append(rng.randrange(MERKLE//m))
    return f


def pack(f, profile):
    low = high = 0
    for (w, r), x in reversed(list(zip(layout(profile), f, strict=True))):
        assert 0 <= x < (r << w)
        low = (low << w) + (x % (1 << w))
        high = high*r + (x >> w)
    return low.to_bytes(2549, "little") + high.to_bytes(203, "little")


def emulate(runner, directory, message, sig, pk, model, outcome):
    with tempfile.TemporaryDirectory() as temp:
        trace = Path(temp) / "hashes"
        cmd = [runner, "verify", directory/"code.bin", directory/"data.bin",
               "--message", message.hex(), "--signature", sig.hex(),
               "--pk", pk.to_bytes(16, "little").hex(), "--hash-log", trace, "--regs",
               "--steps", "550400"]
        result = json.loads(subprocess.check_output(cmd))
        rows = [tuple(line.split()[-2:]) for line in trace.read_text().splitlines()]
    for i, (args, want) in enumerate(zip(rows, model.log)):
        if args != want:
            raise AssertionError(f"hash {i}: {args} != {want}")
    assert len(rows) == len(model.log), (len(rows), len(model.log), result)
    assert result["compressions"] == len(rows)
    assert result["reason"] == ("success" if outcome == "accept" else "halt-nonzero"), result
    if model.result is not None:
        assert model.result == result["regs"][13] + (result["regs"][14] << 64)
    assert result["cycles"] <= 550400
    return result["cycles"]


def test(args):
    if bool(args.runner) != bool(args.directory):
        raise ValueError("pass both --runner and --directory to execute the image")
    rng = Random(2752)
    counts = {}
    maximum = 0

    def run(sig, pk, expected=None, msg=MESSAGE):
        nonlocal maximum
        m = Model()
        try:
            outcome = "accept" if m.run(msg, sig, pk) else "compare"
        except Reject as ex:
            outcome = str(ex)
        assert expected is None or outcome == expected, (outcome, expected)
        if m.result is not None:
            assert len(m.log) == 2257
        if args.runner:
            maximum = max(maximum, emulate(args.runner, args.directory, msg, sig, pk, m, outcome))
        counts[outcome] = counts.get(outcome, 0) + 1
        return m

    if args.pk or args.signature or args.message:
        if not args.pk or not args.signature:
            raise ValueError("supply both --pk and --signature")
        pk = args.pk.read_bytes()
        sig = args.signature.read_bytes()
        msg = args.message.read_bytes() if args.message else MESSAGE
        if (len(pk), len(sig), len(msg)) != (16, 2752, 32):
            raise ValueError("expected raw files of lengths 16, 2752, 32")
        m = run(sig, int.from_bytes(pk, "little"), "accept", msg)
        print("signed input accepted on profile", m.profile, "with", len(m.log), "hashes")
    run(bytes(2752), 0, "compare")
    run((4958).to_bytes(2752, "little"), 0, "digest")
    run(bytes(2549) + b"\xff"*203, 0, "noncanonical")
    # The four salts give one instance of each combination of path lengths.
    for k, salt in enumerate((2, 0, 1, 53)):
        for _ in range(args.samples):
            fields = generated_fields(rng, k, salt)
            sig = pack(fields, k)
            assert unpack(sig, k) == fields
            m = run(sig, 0)
            assert m.profile == k
            if m.result is not None:
                # Synthetic terminal comparison test, not a signed fixture.
                run(sig, m.result, "accept")
                run(sig, m.result - 5 if m.result >= 5 else m.result + 5, "compare")
        bad = [0] * 180
        bad[0] = salt
        bad[140] = (1263 << 101) - 1
        run(pack(bad, k), 0, "leaf")
        bad[140] = 0
        bad[139] = (190214365 << 62) - 1
        run(pack(bad, k), 0, "top")
        bad[139] = 0
        index = sum(profiles(k), []).index(131)
        bad[144+index] = (65537 << 104) - 1
        run(pack(bad, k), 0, "path")
    assert counts.get("accept", 0) > 0
    print("model", counts)
    if args.runner:
        print("all RV64 packets, results and call counts match, maximum observed cycles", maximum)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--runner", type=Path)
    parser.add_argument("--directory", type=Path)
    parser.add_argument("--pk", type=Path, help="16-byte public key file")
    parser.add_argument("--signature", type=Path, help="2,752-byte signature file to check")
    parser.add_argument("--message", type=Path, help="32-byte file (defaults to bytes 20..3f hex)")
    parser.add_argument("--samples", type=int, default=2)
    if not __debug__:
        raise SystemExit("run without -O so the assertions execute")
    test(parser.parse_args())
