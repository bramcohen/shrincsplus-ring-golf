"""Lossless CH15 alternative for all eleven CH14 Store pages.

The new helper elaborates exactly the same raw Nat literals. No new
mathematical assumption or decompression appears in the pricing kernel.
"""
from __future__ import annotations

import argparse
from hashlib import sha256
from itertools import groupby
from pathlib import Path
import re

import Uniform2754ChainStorePackEmit as base
from Uniform2754ChainStorePackEmit import require

ROOT = Path(__file__).resolve().parent
HELPER = "Uniform2754ChainFootprintArchive"
HEADER = f"import {HELPER}\n"
SHA = "9f712fc098e15a975ad4c1ca990cf4bbea1871feccf338a200c5c7166dcdc350"
PAGES_SHA = "6f9587d51de89a6f2dcacffba1acd8d5590e7b60701d186ba728352371bd7f5a"
MASK = (1 << 19) - 1
LIMIT = 1 << 20

# Each codebook gives the predicted change followed by (prefix length,
# literal width) pairs for consecutive intervals starting at zero. Within
# each length, assign canonical prefixes in interval order, low bit first.
# The first sixteen books handle four contexts each for solo offsets,
# paired scales, paired offsets and slots. The final three code run lengths.
BOOKS = (
    (0, [(4,0), (1,8), (4,7), (5,7), (5,8), (3,12), (5,10), (5,13), (3,19)]),
    (-600, [(2,8), (3,8), (4,8), (4,7), (5,7), (5,8), (4,10), (5,9), (4,12), (5,12), (5,11), (5,10), (5,11), (4,11), (5,12), (5,13), (5,19)]),
    (-1800, [(1,11), (4,9), (5,8), (4,10), (5,10), (5,11), (5,10), (3,13), (4,13), (5,13), (5,19)]),
    (-2600, [(2,10), (4,7), (3,9), (4,8), (3,10), (5,7), (4,10), (5,10), (4,7), (5,9), (4,11), (5,13), (5,14), (5,19)]),
    (-540, [(2,8), (3,7), (4,6), (3,8), (4,7), (3,9), (5,7), (3,10), (5,9), (5,10), (5,19)]),
    (-210, [(2,7), (3,6), (5,4), (3,7), (4,6), (4,7), (4,8), (4,9), (5,8), (3,11), (5,11), (5,16)]),
    (-150, [(2,7), (3,6), (4,5), (5,5), (3,8), (4,8), (4,9), (5,8), (3,11), (5,9), (5,10), (5,11), (5,16)]),
    (-90, [(3,5), (4,4), (3,6), (5,4), (4,6), (3,8), (4,7), (5,6), (3,9), (4,9), (5,9), (4,11), (5,11), (5,12), (5,16)]),
    (-150, [(2,7), (3,6), (4,6), (4,7), (4,8), (5,7), (5,8), (5,9), (5,10), (3,11), (4,11), (5,10), (5,11), (5,13), (5,14)]),
    (-500, [(3,8), (5,6), (5,7), (4,9), (1,13), (3,12), (4,11), (5,11), (5,14)]),
    (200, [(5,10), (5,9), (4,9), (5,9), (4,11), (5,10), (4,10), (3,12), (5,10), (2,12), (5,9), (3,12), (5,10), (4,12), (5,13)]),
    (300, [(4,11), (5,10), (5,9), (3,12), (3,13), (3,12), (4,10), (5,9), (3,12), (4,11), (5,10), (4,12), (3,19)]),
    (0, [(2,0), (3,0), (4,0), (3,0), (3,2), (5,0), (4,2), (4,3), (5,2), (5,3), (5,4), (5,6), (5,10)]),
    (0, [(2,0), (3,1), (3,2), (3,3), (3,4), (5,3), (5,2), (5,3), (5,4), (5,5), (5,6), (5,8), (5,10)]),
    (2, [(3,1), (5,0), (3,0), (5,0), (3,3), (3,4), (3,5), (5,3), (3,6), (5,5), (5,6), (5,8), (5,9), (5,10)]),
    (-2, [(5,2), (3,3), (2,5), (5,2), (3,5), (4,4), (5,3), (4,5), (5,4), (4,6), (5,6), (4,8), (4,9), (5,10)]),
    (0, [(1,0), (3,0), (3,1), (4,0), (4,1), (5,1), (4,0), (5,0)]),
    (0, [(1,0), (3,0), (4,0), (5,1), (5,0), (4,2), (5,2), (5,0), (5,3), (5,2), (5,0), (5,4)]),
    (0, [(2,1), (3,0), (4,0), (3,0), (4,0), (4,1), (5,0), (5,2), (5,1), (5,2), (5,0), (5,3), (5,0), (5,4), (5,5), (5,8)]),
)

# Four predictors for the next gap. Each coefficient multiplies one of the
# last thirteen gaps, most recent first. Use a denominator of 2^17.
FILTERS = (
    (669536, -1333688, 1172900, -216430, -285579, 62542, 49753, 65691, -38391, -40361, 26041, 1119, -2067),
    (672711, -1500565, 1804358, -1090146, 76720, 262289, -25892, -105771, 8436, 40131, 143, -16501, 5048),
    (543579, -1039599, 1206867, -941307, 528848, -236456, 96232, -39232, 16589, -7294, 3102, -1047, 188),
    (549406, -973437, 931630, -527655, 192671, -55360, 15907, -4571, 1314, -378, 108, -28, 5),
)
SPANS = (4, 6, 7, 9, 12, 20)


def codebook(bias: int, widths: list[tuple[int, int]]):
    """Assign a prefix to each interval and build the 32-way decode table."""
    slots = [None] * 32
    enc = []
    first = 0
    for length, width in widths:
        require(1 <= length <= 5 and 0 <= width <= 19, "bad interval")
        enc.append((first, length, width))
        first += 1 << width
    cursor = 0
    codes = []
    for start, length, width in sorted(enc, key=lambda r: r[1]):
        count = 1 << (5 - length)
        require(cursor + count <= 32, "overfull prefix space")
        bits = int(f"{cursor // count:0{length}b}"[::-1], 2)
        codes.append((start, bits, length, width))
        for i in range(bits, 32, 1 << length):
            require(slots[i] is None, "overlap")
            slots[i] = (start << 8) + (width << 3) + length
        cursor += count
    table = (bias & MASK) << 1024
    for i, entry in enumerate(slots):
        if entry is not None:
            table |= entry << (32 * i)
    return sorted(codes), table


CODES, TABLES = zip(*(codebook(*book) for book in BOOKS))


def zig(v: int) -> int:
    return 2 * v if v >= 0 else -2 * v - 1


def signed(u: int) -> int:
    return -(u // 2) - 1 if u & 1 else u // 2


def bucket(delta: int, a: int, b: int, c: int) -> int:
    return int(delta >= a) + int(delta >= b) + int(delta >= c)


def pair_value(value: int) -> int:
    return ((value >> 12) << 11) + (value & 2047)


def kind(x: int) -> int:
    return 0 if not x else 2 if (x >> 20) & 0xfffff else 1


def encode_tags(word: int) -> int:
    """Start at the most significant tag. Each run switches to a new kind."""
    require(0 <= word < 1 << (512 * 53), "tag overflow")
    fields = []

    def push(i: int, value: int) -> None:
        for start, code, size, width in CODES[i]:
            if start <= value < start + (1 << width):
                fields.append((code | ((value - start) << size), size + width))
                return
        raise ValueError("tag outside the pinned intervals")

    def change(i: int, diff: int, bits: int = 19) -> None:
        mid = 1 << (bits - 1)
        push(i, zig((diff - BOOKS[i][0] + mid) % (2 * mid) - mid))

    last = single = distance = offset = scale = slot = 0
    chunks = []
    while word:
        chunks.append(word & ((1 << 53) - 1))
        word >>= 53
    for typ, values in groupby(reversed(chunks), kind):
        run = list(values)
        require(last != typ, "bad initial run")
        fields.append(((typ - last) % 3 - 1, 1))
        last = typ
        push(16 + typ, len(run) - 1)
        if not typ:
            continue
        for x in run:
            a, b, s = x & 0xfffff, (x >> 20) & 0xfffff, (x >> 40) & 4095
            require(x >> 52 == 1 and s < 2048, "unknown tag")
            require(not a or (a >= 4096 and a & 2048), "unnormalized offset")
            u = pair_value(a)
            if typ == 1:
                require(s == 0, "slot without scale")
                change(bucket(distance, 256, 1024, 4096), u - single)
                distance, single = abs(u - single), u
            else:
                require(b & 2048, "unnormalized scale")
                v = pair_value(b)
                gap = abs((scale >> 11) - (offset >> 11))
                dv, du = v - scale, u - offset
                change(4 + bucket(gap, 2, 5, 7), dv)
                change(8 + bucket(abs(dv), 256, 512, 1536), du)
                change(12 + bucket(abs(dv) + abs(du), 512, 2048, 8192), s - slot, 11)
                offset, scale, slot = u, v, s
    buf = 1
    for value, size in reversed(fields):
        buf = (buf << size) | value
    return buf


def unpack_tags(buf: int) -> int:
    def take(i: int) -> int:
        nonlocal buf
        tab = TABLES[i]
        rec = (tab >> (32 * (buf & 31))) & 0xffffffff
        prefix, width = rec & 7, (rec >> 3) & 31
        require(prefix != 0, "invalid tag prefix")
        x = (rec >> 8) + ((buf >> prefix) & ((1 << width) - 1))
        buf >>= prefix + width
        return x

    def delta(i: int, old: int, mask: int = MASK) -> int:
        return (old + (TABLES[i] >> 1024) + signed(take(i))) & mask

    def restore(p: int) -> int:
        return ((p >> 11) << 12) + 2048 + (p & 2047)

    word = last = count = single = distance = offset = scale = slot = 0
    while buf > 1:
        last = (last + 1 + (buf & 1)) % 3
        buf >>= 1
        n = take(16 + last) + 1
        count += n
        require(count <= 512, "tag overflow")
        for _ in range(n):
            word <<= 53
            if not last:
                continue
            word += 1 << 52
            if last == 1:
                u = delta(bucket(distance, 256, 1024, 4096), single)
                distance, single = abs(u - single), u
            else:
                gap = abs((scale >> 11) - (offset >> 11))
                v = delta(4 + bucket(gap, 2, 5, 7), scale)
                d = abs(v - scale)
                u = delta(8 + bucket(d, 256, 512, 1536), offset)
                slot = delta(12 + bucket(d + abs(u - offset), 512, 2048, 8192), slot, 2047)
                word += (restore(v) << 20) + (slot << 40)
                offset, scale = u, v
            word += restore(u) if u else 0
    require(buf == 1, "invalid tag sentinel")
    return word


def multiplier(coeffs: tuple[int, ...]) -> int:
    # Convert a prediction on gaps to one on lanes. Doubling the weights
    # reserves one bit to separate exact ties from all lower products.
    require(len(coeffs) == 13, "wrong order")
    weights = [2 * (a - b) for a, b in zip((*coeffs, 0), (0, *coeffs))]
    weights[0] += 1 << 18
    require(sum(map(abs, weights)) * LIMIT < 1 << 46, "filter overflow")
    value = sum(c << (48 * (13 - i)) for i, c in enumerate(weights))
    require(value > 0, "bad leading coefficient")
    return value


MULT = tuple(map(multiplier, FILTERS))
HISTORY = (1 << 672) - 1
ROUND = ((1 << 47) + (1 << 17) + 1) << 624


def predict(history: int, mult: int, prev: int) -> int:
    y = (((history * mult + ROUND) >> 642) & ((1 << 30) - 1)) - (1 << 29)
    return max(prev, min(LIMIT, y))


def row_codes(lanes: list[int]) -> list[tuple[int, int]]:
    """Find the least-cost contiguous partition of the 47 interior lanes."""
    require(lanes[0] == LIMIT and lanes[-1] == 0, "unexpected endpoints")
    prev = history = 0
    values = [[], [], [], []]
    for y in lanes[-2:0:-1]:
        require(prev <= y <= LIMIT, "increasing prototype")
        for v, m in zip(values, MULT):
            v.append(zig(y - predict(history, m, prev)))
        history, prev = ((history << 48) & HISTORY) | y, y
    cost = [0] * 48
    path = [None] * 47
    for i in range(46, -1, -1):
        best = 1 << 20
        for k, span in enumerate(SPANS):
            end = min(47, i + span)
            remain = 9 + cost[end]
            if remain < best:
                for m, row in enumerate(values):
                    width = max(row[i:end]).bit_length()
                    head = (23*k + width)*4 + m
                    bits = remain + (end - i) * width
                    if head < 512 and bits < best:
                        best = bits
                        path[i] = end, head, width, row
            if end == 47:
                break
        cost[i] = best
    fields = []
    i = 0
    while i < 47:
        end, code, width, row = path[i]
        fields.append((code, 9))
        fields.extend((v, width) for v in row[i:end])
        i = end
    require(sum(size for _, size in fields) == cost[0], "inconsistent path")
    return fields


def encode_shapes(word: int) -> int:
    require(0 <= word < 1 << (64 * 1029), "shape overflow")
    buf = 1
    while word:
        x, word = word & ((1 << 1029) - 1), word >> 1029
        row = [(x >> (21 * i)) & 0x1fffff for i in range(49)]
        for v, width in reversed(row_codes(row)):
            buf = (buf << width) | v
    return buf


def unpack_shapes(buf: int) -> int:
    """Use thirteen individual gaps, independently of the packed dot product."""
    word = 0
    for _ in range(64):
        if buf == 1:
            break
        row = lane = count = 0
        gaps = [0] * 13
        while count < 47:
            header, buf = buf & 511, buf >> 9
            block, width = divmod(header >> 2, 23)
            coeffs = FILTERS[header & 3]
            for _ in range(min(47 - count, SPANS[block])):
                num = sum(c * d for c, d in zip(coeffs, gaps))
                pred = min(LIMIT, lane + max(0, (num + 65536) // 131072))
                v = pred + signed(buf & ((1 << width) - 1))
                buf >>= width
                require(lane <= v <= LIMIT, "inconsistent lanes")
                gaps = [v - lane, *gaps[:12]]
                lane, row = v, (row << 21) + v
                count += 1
        word = (word << 1029) + (row << 21) + LIMIT
    require(buf == 1, "invalid prototype sentinel")
    return word


TERM = re.compile(r'\((artags|arshapes)% "([^"]+)"\)')


def decoder() -> bytes:
    text = (ROOT / f"{HELPER}.lean").read_text(encoding="utf8")
    for name, data in (("books", TABLES), ("filters", MULT), ("spans", SPANS)):
        literals = text.split(f"private def {name} : Array Nat := #[", 1)[1].split("]", 1)[0]
        require(tuple(int(x, 0) for x in literals.split(",")) == data, f"wrong {name}")
    return text.encode("utf8")


def inputs() -> dict[str, bytes]:
    files = {name: base.read(name) for name in [base.STORE, *base.PARTS]}
    require(sha256(b"".join(files.values())).hexdigest() == SHA, "unexpected archive inputs")
    return files


def encode(source: bytes) -> bytes:
    def line(m: re.Match[str]) -> str:
        name, pack = ("artags", encode_tags) if m[1] == "tags" else ("arshapes", encode_shapes)

        def term(lit: re.Match[str]) -> str:
            return f'({name}% "{base.armor(pack(int(lit[0], 16)))}")'

        body, n = base.LITERAL.subn(term, m[0])
        require(n > 0, "missing archive literals")
        return body

    text, n = base.BLOCK.subn(line, source.decode("utf8"))
    require(n == 2, "expected tags and protos")
    return (HEADER + text).encode("utf8")


def reconstruct(src: bytes) -> bytes:
    def expand(m: re.Match[str]) -> str:
        unpack = unpack_tags if m[1] == "artags" else unpack_shapes
        return hex(unpack(base.bits(m[2])))

    text = src.decode("utf8")
    require(text.startswith(HEADER), "wrong decoder import")
    return TERM.sub(expand, text[len(HEADER):]).encode("utf8")


def modules(isolated: bool = False) -> dict[str, bytes]:
    originals = inputs()
    files = {HELPER: decoder()}
    if isolated:
        files["ArchiveInputs"] = base.audit_inputs()
    for i, name in enumerate(base.PARTS):
        source = originals[name]
        page = encode(source)
        if isolated:
            old, new = b"import Uniform2754ChainCompactPages\n", b"import ArchiveInputs\n"
            files[f"Base{i}"] = base.rename(source.replace(old, new))
            files[f"Packed{i}"] = page.replace(old, new)
            files[f"Verify{i}"] = base.audit_page(i)
        else:
            files[name] = page
    if isolated:
        files["VerifyDirectory"] = base.audit_index()
    else:
        files[base.STORE] = originals[base.STORE]
    return files


def verify(files: dict[str, bytes], isolated: bool = False) -> tuple[int, int]:
    originals = inputs()
    if isolated:
        expected_names = {HELPER, "ArchiveInputs", "VerifyDirectory"}
        expected_names.update(f"{tag}{i}" for i in range(11) for tag in ("Base", "Packed", "Verify"))
    else:
        expected_names = {HELPER, *originals}
    require(files.keys() == expected_names, "unexpected source set")
    require(files[HELPER] == decoder(), "decoder mismatch")
    if isolated:
        require(files["ArchiveInputs"] == base.audit_inputs(), "input interface mismatch")
        require(files["VerifyDirectory"] == base.audit_index(), "directory audit mismatch")
    else:
        require(files[base.STORE] == originals[base.STORE], "directory mismatch")
    size = len(files[HELPER]) + len(originals[base.STORE])
    count = 0
    digest = sha256()
    for i, name in enumerate(base.PARTS):
        if isolated:
            new, old = b"import ArchiveInputs\n", b"import Uniform2754ChainCompactPages\n"
            expected = base.rename(originals[name].replace(old, new))
            require(files[f"Base{i}"] == expected, f"bad reference {i}")
            require(files[f"Verify{i}"] == base.audit_page(i), f"bad comparison {i}")
            page = files[f"Packed{i}"].replace(new, old)
        else:
            page = files[name]
        require(reconstruct(page) == originals[name], f"archive mismatch for {name}")
        digest.update(page)
        count += len(TERM.findall(page.decode("utf8")))
        size += len(page)
    require(count == 1146, "wrong number of literals")
    require(digest.hexdigest() == PAGES_SHA, "noncanonical page encoding")
    return count, size


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--isolated", action="store_true", help="emit all 70 equality checks")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--check", action="store_true", help="also check emitted files in Lean")
    group.add_argument("--verify-only", action="store_true", help="verify an existing output")
    args = parser.parse_args()
    dest = args.out.resolve()
    if not args.verify_only:
        if dest.exists() and (not dest.is_dir() or any(dest.iterdir())):
            parser.error("expected new or empty output directory")
        dest.mkdir(parents=True, exist_ok=True)
        sources = modules(args.isolated)
        for name, data in sources.items():
            with (dest / (name + ".lean")).open("xb") as file:
                file.write(data)
    actual = {p.stem: p.read_bytes() for p in dest.glob("*.lean")}
    if not args.verify_only:
        require(sources == actual, "emitted file mismatch")
    count, size = verify(actual, args.isolated)
    print(f"Verified {count} literals, production archive {size} bytes", flush=True)
    if args.check:
        from Uniform2754ChainFootprintPanels import verify as check
        check(dest, {n: s.decode("utf8") for n, s in sources.items()})


if __name__ == "__main__":
    main()
