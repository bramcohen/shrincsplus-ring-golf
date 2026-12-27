"""Replay a synthetic honest signing and verification on the pinned images.

Supply KeygenImage2752.lean, SignImage2752.lean and the exported verifier
directory, in order. All inputs and replies are artificial. The test only
uses local files and does not print any key or signature bytes.
"""

import argparse
from collections import Counter
from hashlib import sha256
from pathlib import Path
import re
import sys
from tempfile import TemporaryFile

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeSelection as selection
import Uniform2754WorkerThreeSignerSlots as slots
from Uniform2754WorkerThreeLowerInputs import reply as lower
from Uniform2754WorkerThreeReadFrames import layout, RECTANGLES
from Uniform2754WorkerThreeRingImage import BASE, Verifier
from Uniform2754WorkerThreeRingTrace import add, branch, imm, ld, lui, sd, shl, sub, word
from Uniform2754WorkerThreeUpperInputs import NX, decode, fixture, screen

SECRET = int.from_bytes(bytes(range(32)), "little")
MESSAGES = (int.from_bytes(b"A" * 32, "little"), int.from_bytes(b"B" * 32, "little"))
PERIOD = 1 << 92
START = PERIOD - 2
NODE = (1 << 116) + 1717
TOP = (NODE + (241 << 19), NODE + (741 << 19))
ROOT = (0x80003200, 0x80003A00, 0x280003A00)
LEAVES = (381, 982, 323, 405)
DRAWS = tuple(n * 19 // 37 for n in NX)
HALT = 0x1374
SUCCESS = 0x74BC


class Keygen(slots.Image):
    def __init__(self, src):
        words = []
        for name in ("entryWords", "rootWords", "treeWords"):
            b = src.split("def " + name + " : List (BitVec 32) := [", 1)[1].split(
                "]", 1
            )[0]
            words.extend(int(x, 16) for x in re.findall("0x[0-9a-f]{8}", b))
        assert "⟨entryWords ++ rootWords ++ treeWords, []⟩" in src
        code = b"".join(slots.little(x, 4) for x in words)
        assert (
            sha256(code).hexdigest()
            == "f268a2d9da03dd45d8a15e68934574aa75942f022e176749b564315a7544e0bf"
        )
        self.ops = words
        self.mem = bytearray(1 << 24)
        self.x = [0] * 32
        self.x[2] = len(self.mem)
        self.put(0, SECRET, 32)


def tree_frame(sign, src):
    """Classify every common load and check writes to both return registers."""
    loads = {}
    links = {}
    hashes = []
    for pc in range(0x5808, 0x621C, 4):
        w = sign[(pc - 4096) // 4]
        op, rd, f, base = w & 127, w >> 7 & 31, w >> 12 & 7, w >> 15 & 31
        if op == 3:
            assert f in (3, 6)
            loads[pc] = (base, slots.signed(w >> 20, 12), 8 if f == 3 else 4)
        if op in (3, 19, 51, 55, 103, 111):
            if rd in (1, 31):
                links[pc] = (op, rd)
        elif w == 0x73:
            hashes.append(pc)
        else:
            assert op in (35, 99)
    assert links == {
        0x5814: (111, 1),
        0x5D14: (3, 31),
        0x5D28: (19, 31),
        0x5DFC: (3, 1),
        0x5ED4: (111, 31),
        0x5F58: (111, 31),
    }
    assert hashes == [0x5BB8, 0x5BFC, 0x5E88, 0x60AC]

    # The base invariants are proved in §2.2. Check PCs, displacements and
    # widths against the intervals there. Every load must occur exactly once.
    def group(base, size, extent, sites, offsets):
        for pc, offset in zip(sites, offsets, strict=True):
            assert loads.pop(pc) == (base, offset, size), hex(pc)
            assert offset % size == 0 and 0 <= offset <= extent - size

    assert len(loads) == 100
    group(0, 8, 32, (0x5E48, 0x5E50), (16, 24))
    group(3, 8, 16, (0x5834, 0x5DFC), (8, 0))
    group(12, 8, 32, (0x5C04, 0x5C08, 0x5C0C, 0x60B0, 0x60B4, 0x60B8), (0, 8, 16) * 2)
    group(28, 4, 4, (0x5ED0,), (0,))
    group(30, 8, 24, (0x5F4C, 0x5F50, 0x5F54), (0, 8, 16))
    group(22, 8, 48, (0x6044, 0x604C, 0x6054, 0x6068, 0x6070, 0x6078), range(0, 48, 8))
    group(28, 8, 528, range(0x6100, 0x6144, 8), range(456, 528, 8))
    group(
        8,
        8,
        72,
        (0x5B60, 0x5B68, 0x5B70, 0x5B7C, 0x5B84, 0x5B8C, 0x5B98, 0x5BA0, 0x5BA8),
        range(0, 72, 8),
    )

    # Current, child, sibling and parent frames. x28 names the left child.
    group(4, 8, 64, (0x5B44, 0x5BCC), (32, 32))
    group(
        4,
        4,
        64,
        (
            0x5A40,
            0x5A44,
            0x5A4C,
            0x5A54,
            0x5A60,
            0x5A70,
            0x5A88,
            0x5A8C,
            0x5B40,
            0x5B48,
            0x5B4C,
            0x5C2C,
            0x5C40,
            0x5C70,
            0x5CC8,
            0x5CD0,
            0x5CD8,
            0x5CDC,
            0x5CE0,
            0x5D04,
            0x5D3C,
            0x5D40,
            0x5D60,
            0x5D70,
            0x5D88,
            0x5D8C,
        ),
        (
            4,
            8,
            16,
            24,
            16,
            28,
            20,
            24,
            40,
            4,
            0,
            4,
            20,
            0,
            4,
            16,
            0,
            4,
            48,
            16,
            0,
            44,
            52,
            56,
            48,
            52,
        ),
    )
    group(8, 4, 64, (0x5A98, 0x5AAC, 0x5AC8, 0x5B18, 0x5B1C), (0, 0, 44, 0, 44))
    group(9, 4, 64, (0x5A9C, 0x5AC0, 0x5B24, 0x5B2C, 0x5C44), (0, 44, 44, 0, 12))
    group(28, 4, 128, (0x5D08, 0x5D0C, 0x5D14, 0x5D18), (48, 52, 112, 116))

    # Entries, then 32-bit pointers into the entry lists.
    group(8, 4, 32, (0x5D48, 0x5D50), (16, 20))
    group(14, 4, 32, (0x5DA0,), (28,))
    group(16, 4, 32, (0x5ADC,), (24,))
    group(16, 8, 32, (0x5C78, 0x5C80), (0, 8))
    group(20, 4, 32, (0x5AD4,), (24,))
    for reg, first, label, final in ((17, 0x5BD4, 0x5D2C, 0x5DD0), (18, 0x5BE4, 0x5D30, 0x5DD8)):
        group(reg, 4, 32, (label,), (24,))
        group(reg, 8, 32, (first, first + 8, final, final + 4), (0, 8, 0, 8))
    for reg, pc in ((8, 0x5D98), (29, 0x5D20), (31, 0x5D24)):
        group(reg, 4, 4, (pc,), (0,))
    assert not loads, loads

    # First column of the first leaf. The mark is stored before the exit test.
    def at(pc):
        return sign[(pc - 4096) // 4]

    assert at(0x5F1C) == imm(9, 0, 0)
    assert at(0x5F74) == imm(29, 0, 0)
    assert at(0x5F78) == imm(23, 0, 42)
    assert at(0x5F7C) == imm(20, 9, 1, 3)
    assert at(0x5F80) == sub(23, 23, 20)
    assert at(0x5FA8) == branch(0, 29, 23, 0x60DC - 0x5FA8)
    assert at(0x5FAC) == imm(20, 9, 13, 3)
    assert at(0x5FB0) == branch(1, 20, 0, 0x6090 - 0x5FB0)
    assert at(0x60D4) == imm(29, 29, 1)
    assert at(0x60D8) & 0xFFF == 111 and slots.jump_to(0x60D8, at(0x60D8)) == 0x5F94
    machines = []
    for msg in MESSAGES:
        vm = slots.Image(src)
        vm.x[2] = slots.ROM
        vm.put(0, SECRET, 32)
        vm.put(48, msg, 32)
        machines.append(vm)
    left, right = machines
    marks = []
    skipped = 0
    start = 4096
    stops = (0x5808, 0x5E88, 0x5E8C, 0x5F94, 0x5F98, 0x60AC, 0x60B0, 0x60DC)
    for stop in stops:
        traces = []
        for vm in machines:
            trace = []
            traces.append(trace)

            def visit(pc, _w):
                nonlocal skipped
                trace.append(pc)
                if vm is left:
                    if pc == 0x5F94:
                        marks.append((vm.x[9], vm.x[23], vm.x[29]))
                    if 0x5EFC <= pc < 0x5F1C or 0x5F94 <= pc < 0x5FA8:
                        skipped += 1

            assert vm.run(start, stop, reply=table, trace=visit, limit=200000) == stop
        assert traces[0] == traces[1] and left.x == right.x
        assert left.mem[:48] == right.mem[:48]
        assert memoryview(left.mem)[80:] == memoryview(right.mem)[80:]
        assert tuple(vm.get(48, 32) for vm in machines) == MESSAGES
        start = stop
    assert marks == [(0, 41, j) for j in range(42)]
    assert skipped == 8 + 5 * len(marks) == 218 and 8 + 98 - skipped <= 4
    print(
        "tree frame: 100 loads, 6 link-register writes, 4 HASH sites, first column saves", skipped
    )


def tree_match(kg, sg):
    """Compare both HT3 bodies and propagate possible register differences."""
    sign = slots.Image(sg).ops
    key = Keygen(kg).ops
    tree_frame(sign, sg)

    def before(p):
        return p - 0x1148 + 0x5808 + 32 * (p > 0x183C) + 20 * (p > 0x18B4)

    def at(p):
        return p - 0x1148 + 0x5808 + 32 * (p >= 0x183C) + 20 * (p >= 0x18B4)

    insertions = {
        0x183C: (
            imm(6, 0, 945),
            word(51, 6, 0, 6, 32 + 4),
            shl(24, 6, 4),
            shl(6, 6, 2),
            lui(20, 0x830000),
            add(24, 24, 20),
            lui(20, 0xE40000),
            add(6, 6, 20),
        ),
        0x18B4: (
            sd(13, 24, 0),
            sd(14, 24, 8),
            sd(15, 6, 0, 2),
            imm(24, 24, 16),
            imm(6, 6, 4),
        ),
    }
    for p, words in insertions.items():
        assert sign[(before(p) - 4096) // 4 : (at(p) - 4096) // 4] == words
    assert len(key) == 714 and before(0x1B28) == 0x621C
    pcs = set(range(0x1148, 0x1B28, 4))
    changed = set()
    direct = 0
    jalrs = {}
    for p in pcs:
        s = at(p)
        w = key[(p - 4096) // 4]
        z = sign[(s - 4096) // 4]
        op = w & 127
        if op in (99, 111):
            dest = slots.jump_to(p, w)
            mask = 0x1FFF07F if op == 99 else 0xFFF
            assert dest in pcs and (z & mask) == (w & mask)
            assert slots.jump_to(s, z) == before(dest)
            direct += 1
        else:
            assert w == z
        if w != z:
            changed.add(p)
        if op == 103:
            jalrs[p, s] = w
        if op not in (111, 103) or op == 111 and w >> 7 & 31:
            assert s + 4 == before(p + 4)
    assert changed == {0x1814, 0x1878, 0x19E4, 0x1A08, 0x1A60, 0x1A68}
    # Both images must use jalr x0, 0(x1) or jalr x0, 0(x31) at these pairs.
    assert jalrs == {
        (0x1740, 0x5E00): 0x00008067,
        (0x1A6C, 0x6160): 0x00008067,
        (0x1B0C, 0x6200): 0x000F8067,
        (0x1B24, 0x6218): 0x000F8067,
    }

    # Memory equivalence and packet/return addresses are justified in the note.
    # This check is on register uses. At joins take the union of possible differences.
    todo = [(0x1148, None, None, {1, 2, 10, 12, 13, 14, 15, 16})]
    may = {}
    frame_ops = {}
    right_reads = set()
    inverse = {at(p): p for p in pcs}
    while todo:
        p, phase, tmp, diff = todo.pop()
        assert p in pcs
        cell = (p, phase, tmp)
        if cell in may and diff <= may[cell]:
            continue
        diff = may.get(cell, set()) | diff
        may[cell] = diff.copy()
        if p == 0x183C:
            assert 4 not in diff
            diff |= {6, 20, 24}
        if p == 0x18B4:
            assert not ({13, 14, 15} & diff)
        w = key[(p - 4096) // 4]
        s = at(p)
        op = w & 127
        a, b, d = w >> 15 & 31, w >> 20 & 31, w >> 7 & 31
        if op in (35, 51, 99):
            uses = {a, b}
        elif op in (3, 19, 103):
            uses = {a}
        elif w == 0x73:
            uses = {5, 10, 11, 12}
        else:
            assert op in (55, 111)
            uses = set()
        writes_reg = op in (3, 19, 51, 55, 111)
        if 0x5818 <= s <= 0x5E00:
            if 3 in uses or (writes_reg and d == 3):
                frame_ops[s] = w
            if 31 in uses:
                assert phase == 2 and 31 not in diff
                right_reads.add(s)
        if s == 0x580C:
            assert w == sd(1, 3, 0)
            uses.remove(1)
        if op == 103:
            assert d == 0 and w >> 20 == 0 and a == (1 if s <= 0x6160 else 31)
            uses.remove(a)
        assert not uses & diff, (hex(s), uses & diff)
        if writes_reg:
            diff.discard(d)
        if s == 0x5DFC:
            assert w == ld(1, 3, 0)
            diff.add(1)
        if op == 111 and d:
            assert (s, d) in ((0x5814, 1), (0x5ED4, 31), (0x5F58, 31))
            diff.add(d)
        # A stored pair resumes the x31 loop only in phase two.
        # Track x7 and the temporary x7-1 to separate the three cases.
        if writes_reg:
            if d == 7:
                phase = w >> 20 if op == 19 and a == 0 and w >> 12 & 7 == 0 else None
            if d == 16:
                tmp = phase - 1 if phase is not None and w == imm(16, 7, -1) else None
        take = None
        if op == 99 and not b and w >> 12 & 7 in (0, 1):
            known = {7: phase, 16: tmp}.get(a)
            if known is not None:
                take = (known != 0) == bool(w >> 12 & 1)

        def push(target):
            todo.append((target, phase, tmp, diff))

        if op in (99, 111) and take is not False:
            push(slots.jump_to(p, w))
        if op == 103:
            if s == 0x6160:
                push(inverse[0x5818])
            elif s != 0x5E00:
                for t in (0x5ED8, 0x5F5C):
                    push(inverse[t])
        elif op != 111 and take is not True:
            push(p + 4)
    assert {p for p, _, _ in may} == pcs
    assert frame_ops == {
        0x5818: lui(3, 0xB2000),
        0x5820: sd(8, 3, 16, 2),
        0x5834: ld(8, 3, 8),
        0x5DFC: ld(1, 3, 0),
    }
    assert right_reads == {0x5D1C, 0x5D24, 0x5D28}
    assert {v for p, v, _ in may if at(p) == 0x5CB4} == {2}
    print(
        "tree words",
        len(pcs),
        "direct branches and jumps",
        direct,
        "relocated",
        len(changed),
        "extra",
        13,
    )


def digest(loc, which, *, different=False):
    a, b, c, d = loc
    k = int(b >= 960) + 2 * int(d >= 312)
    w, _, n = RECTANGLES[k]
    place = (
        sum(x * y * z for x, y, z in RECTANGLES[:k])
        + ((d % 312) * w + b % 960) * n
        + which * (n - 1)
    )
    y, x = divmod(place, 4992)
    q, y = divmod(y, 2160)
    mark = slots.token(TOP[int(d < 256)])
    if different:
        mark = (mark + 1) % slots.T
    i, j = divmod((q + 29 * 196 * which) * slots.T + mark, 33546)
    depth = 4 + k % 2 + k // 2
    o = (1 << depth) - 1 if which else 0
    route = 0x155555555555 if which else 0x2AAAAAAAAAAA
    raw = (
        a + (c << 9) + ((x % 128) << 18) + ((y % 16) << 25) + (o << 29) + (route << 35)
    )
    V = i * slots.D + x // 128 + 39 * (y // 16) + 5265 * (255**3 - 1) * which
    W = (16773 * slots.P - 1) * which
    Z = j * slots.P + which * (slots.P - 1)
    answer = (raw & slots.MASK) + (((V << 14) + (raw >> 64 & 16383)) << 64)
    answer += (((W << 2) + (raw >> 78 & 3)) << 128) + (((Z << 1) + (raw >> 80)) << 192)
    meta, _ = layout(answer)
    assert meta[1:] == (*loc, route, o, depth, mark, k)
    return answer


def table(q):
    """Fixed test double for the one-block reply operation."""
    word = q & slots.MASK
    tag = word & 255
    if tag == 1:
        return fixture(q)
    if tag == 231:
        return lower(q)
    if tag == 2:
        assert q == 2 + ((SECRET & ((1 << 128) - 1)) << 64) + ((q >> 192) << 192)
        return START + (179 << 203)
    if tag == 3:
        s = q >> 64 & ((1 << 128) - 1)
        which = MESSAGES.index(q >> 192)
        assert q == 3 + (s << 64) + (MESSAGES[which] << 192)
        assert s in (START, START + 1, 0)
        if s == START:
            return (1 << 256) - 1
        return digest(LEAVES, which, different=s != 0)
    if tag == 4:
        l = word >> 8 & 3
        return NX[l] * (NODE % slots.CARRY[l]) + DRAWS[l]
    assert tag == 0
    if word in ROOT or word & 4095 == 0:
        return fixture(q)
    kind = word & 4095
    assert kind in (256, 512, 1280, 1536, 2304), hex(word)
    if kind == 512 and word >> 12 & 15 == 3 and word >> 28 & 15 == 7:
        return TOP[word >> 16 & 4095]
    return NODE


def halt(vm, pc):
    assert vm.ops[(pc - 4096) // 4] == 0x73 and (vm.x[5], vm.x[10]) == (1, 0)


def keygen(src, stream):
    kg = Keygen(src)
    root = []

    def reply(q):
        if q & slots.MASK in ROOT:
            root.append(q)
        else:
            assert not root
            stream.write(slots.little(q, 64))
        return table(q)

    end = 0x1000 + 4 * next(
        i for i, w in enumerate(kg.ops) if w == 0x73 and kg.ops[i - 1] == 0x513
    )
    halt(kg, kg.run(4096, end, reply=reply, limit=100000000))
    pk = kg.get(32, 16)
    assert len(root) == 3 and root[0] == ROOT[0] + (TOP[0] << 128) + (TOP[1] << 256)
    assert [q & slots.MASK for q in root] == list(ROOT)
    assert pk == sum(y >> 19 for y in TOP) % 5 + 5 * (
        table(root[-1]) % ((1 << 128) // 5)
    )
    print("keygen tree calls", stream.tell() // 64, "root calls", len(root), flush=True)
    return pk, root


def sign(src, which, top, common):
    vm = slots.Image(src)
    m = MESSAGES[which]
    vm.x[2] = slots.ROM
    vm.put(0, SECRET, 32)
    vm.put(48, m, 32)
    top.seek(0)
    common.seek(0)
    totals = Counter()
    specific = []

    def reply(q):
        tag = q & 255
        totals[tag] += 1
        if tag == 2:
            assert not specific and not top.read(1)
            assert q == 2 + ((SECRET & ((1 << 128) - 1)) << 64) + (m << 192)
        if tag in (2, 3):
            specific.append(q)
        else:
            body = slots.little(q, 64)
            if not specific:
                assert body == top.read(64)
            if which:
                assert body == common.read(64)
            else:
                common.write(body)
        return table(q)

    stop = vm.run(4096, (SUCCESS, HALT), reply=reply, limit=500000000)
    assert stop == SUCCESS, (totals, vm.get(slots.STATE), vm.get(slots.STATE + 8))
    halt(vm, stop)
    if which:
        assert not common.read(1)
    assert len(specific) == 4 and totals[2] == 1 and totals[4] == 4
    assert specific[1:] == [3 + (s << 64) + (m << 192) for s in (START, START + 1, 0)]
    assert vm.get(slots.STATE) == 3 and vm.get(slots.STATE + 8) == 1
    assert vm.get(slots.STATE + 56) == slots.field(144)
    meta, _ = layout(table(specific[-1]))
    assert [vm.get(4320 + 8 * i) for i in range(8)] == list(meta[:8])
    assert vm.get(slots.STATE + 48) == meta[9]
    fields = [vm.get(slots.field(i), 24) for i in range(180)]
    assert fields[0] == 0 and fields[139] == slots.top(TOP[0])
    assert bytes(vm.mem[:32]) == slots.little(SECRET, 32) and vm.get(48, 32) == m
    print(
        "sign",
        which,
        "calls",
        totals.total(),
        "common",
        common.tell() // 64,
        "by tag",
        sorted(totals.items()),
        flush=True,
    )
    return vm.get(80, 2752), fields, specific[-1]


def verify(export, pk, root, which, common, entry):
    b, fields, ticket = entry
    vm = Verifier(export)
    vm.x = [0] * 32
    vm.x[2] = BASE
    vm.running = False
    vm.put(32, pk, 16)
    vm.put(48, MESSAGES[which], 32)
    vm.put(80, b, 2752)
    calls = []

    def reply(q):
        calls.append(q)
        return table(q)

    stop = vm.run(4096, (4380, 6492, 8916, 12588), reply=reply, limit=500000)
    assert stop == 12588, (stop, len(calls))
    halt(vm, stop)
    assert len(calls) == 2257 and calls[0] == ticket and calls[-3:] == root
    assert (
        vm.get(80, 2752) == b
        and vm.get(32, 16) == pk
        and vm.get(48, 32) == MESSAGES[which]
    )
    for i, x in enumerate(fields[1:]):
        p = 0x2000 + 32 * i if i < 143 else 0x5000 + 32 * (i - 143)
        assert vm.get(p, 24) == x
    # Compare full inputs, keeping multiplicities. Only the ticket and
    # the three key-generation calls are outside the common stream.
    needed = Counter(slots.little(x, 64) for x in calls[1:-3])
    common.seek(0)
    while q := common.read(64):
        if q in needed:
            needed[q] -= 1
            if needed[q] == 0:
                del needed[q]
    assert not needed, len(needed)
    print(
        "verify",
        which,
        "calls",
        len(calls),
        "matched to signer",
        len(calls) - 3,
        "and keygen",
        3,
        flush=True,
    )
    return calls


def honest(kg, sg, export):
    assert all(screen(l, decode(l, x)) for l, x in enumerate(DRAWS))
    with TemporaryFile() as top, TemporaryFile() as common:
        pk, root = keygen(kg, top)
        visits = []
        for which in range(2):
            entry = sign(sg, which, top, common)
            queries = verify(export, pk, root, which, common, entry)
            visits.append((entry[1], queries))
        (f, a), (g, b) = visits
        assert f[48:138] == g[48:138] and f[1:48] != g[1:48]
        assert f[139:144] == g[139:144] and f[150:] == g[150:]
        assert a[551:] == b[551:] and a[1:551] != b[1:551]
        print(
            "replayed upper calls",
            len(a) - 551,
            "from first draw through key comparison",
        )


SCAN = 0x1238
JOIN = (0x1C88, 0x1E10, 0x1F74, 0x7190, 0x7248, 0x7300)


def control(src):
    vm = slots.Image(src)
    words = {4096 + 4 * i: w for i, w in enumerate(vm.ops)}
    calls = {
        0x11A0,
        0x1268,
        0x2130,
        0x268C,
        0x2C54,
        0x31B0,
        0x3AD0,
        0x3B14,
        0x3E88,
        0x407C,
        0x45A4,
        0x45E4,
        0x4628,
        0x49A0,
        0x4BA8,
        0x50A8,
        0x50E8,
        0x512C,
        0x54A4,
        0x5698,
        0x5BB8,
        0x5BFC,
        0x5E88,
        0x60AC,
        0x6B54,
        0x6C04,
        0x6C68,
        0x6FBC,
        0x70A4,
        0x7110,
        0x7934,
        0x8118,
        0x897C,
    }
    assert words[0x1010] == branch(1, 10, 0, 8)
    assert [words[p] for p in range(0x5DD0, 0x5DE4, 4)] == [
        ld(12, 17, 0),
        ld(13, 17, 8),
        ld(15, 18, 0),
        ld(16, 18, 8),
        imm(10, 0, 1),
    ]
    assert [words[p] for p in range(0x6D8C, 0x6DA4, 4)] == [
        lui(6, 0x80000),
        shl(7, 26, 13),
        add(7, 6, 7),
        sd(0, 6, 56),
        imm(6, 6, 64),
        branch(6, 6, 7, -8),
    ]
    assert len(calls) == 33
    assert {pc for pc, w in words.items() if w == 0x73} == calls | {HALT, SUCCESS}
    assert [words[HALT - j] for j in (8, 4)] == [imm(5, 0, 1), imm(10, 0, 1)]
    assert [words[SUCCESS - j] for j in (8, 4)] == [imm(10, 0, 0), imm(5, 0, 1)]
    for ret, target, path, failed in zip(
        JOIN,
        (0x4D18, 0x41EC, 0x3748, 0x74C0, 0x7C28, 0x840C),
        (0x1C9C, 0x1E24, 0x1F88, 0x71A4, 0x725C, 0x7314),
        (0x142C, 0x143C, 0x1450, 0x1450, 0x1450, 0x1450),
        strict=True,
    ):
        assert (
            words[ret - 4] & 4095 == 239
            and slots.jump_to(ret - 4, words[ret - 4]) == target
        )
        assert words[ret] == imm(6, 0, 4)
        assert words[ret + 4] == branch(1, 10, 6, 8)
        assert words[ret + 12] == branch(1, 10, 0, path - ret - 12)
        for pc, to in ((ret + 8, 0x136C), (ret + 16, failed)):
            assert words[pc] & 4095 == 111 and slots.jump_to(pc, words[pc]) == to
    print("static HASH sites", len(calls), "HALTs", 2, "dispatch blocks", len(JOIN))


def clone(vm):
    from copy import copy

    v = copy(vm)
    v.mem = vm.mem.copy()
    v.x = vm.x.copy()
    return v


def check_exit(vm, pc):
    assert pc == HALT and vm.ops[(pc - 4096) // 4] == 0x73
    assert (vm.x[5], vm.x[10]) == (1, 1)


def owner_setup(vm, d, slot):
    """At MenuReady use the current p and d but leave old private work in place."""
    n = 1 << d
    assert vm.get(4376) == d
    p = vm.get(4320)
    # Model arbitrary earlier control, frames, flags, and list contents.
    high = selection.ENTRIES + 72 * sum(
        selection.shape(d, j)[1] for j in range(1, 2 * n)
    )
    old = bytes([0xA5 if slot & 1 else 0x5A])
    vm.mem[0x80000:high] = old * (high - 0x80000)
    vm.put(slots.STATE + 40, 13)
    vm.x[26] = n
    ctl = 0x100000
    loads = []
    markers = []

    def trace(pc, w):
        if pc == 0x7164:
            markers.append((vm.get(4320), vm.get(slots.STATE + 8)))
        if w & 127 == 3:
            addr = (vm.x[w >> 15 & 31] + slots.signed(w >> 20, 12)) & slots.MASK
            loads.append(addr)

    vm.run(0x6D8C, selection.SEEK[d], trace=trace)
    assert markers == [(p, slot)] and 1 <= slot <= 26
    assert loads == [4320, 4376, ctl + 8]
    assert vm.get(slots.STATE + 40) == 0
    assert vm.get(ctl) == JOIN[d - 1] and vm.get(ctl + 8) == p
    assert vm.get(ctl + 16, 4) == 722181
    assert vm.x[7] == vm.x[26] == 0
    assert vm.x[4] == vm.x[6] == selection.frame(d, 1)
    assert vm.x[28] == selection.frame(d, 2 * n - 1)
    assert vm.get(0x2008) == p
    for a in range(0x80000, 0x80000 + 8192 * n, 64):
        assert vm.get(a + 56) == 0 and vm.mem[a : a + 56] == old * 56
    pos = selection.ENTRIES
    for j in range(1, 2 * n):
        base = selection.frame(d, j)
        cap = selection.shape(d, j)[1]
        assert vm.get(base, 4) == vm.get(base + 4, 4) == pos
        assert vm.get(base + 8, 4) == pos + 32 * cap
        assert vm.get(base + 24) == 0
        assert vm.get(base + 48, 4) == vm.get(base + 52, 4) == pos + 64 * cap
        assert vm.get(base + 56, 4) == pos + 68 * cap
        pos += 72 * cap
    assert pos == high and vm.mem[selection.ENTRIES : high] == old * (
        high - selection.ENTRIES
    )


def returns(src):
    """Isolate the scan, dispatch and failure handlers. Supply tree results here."""
    initial = slots.Image(src)
    initial.x[2] = slots.ROM
    initial.put(0, SECRET, 32)
    initial.put(48, MESSAGES[0], 32)
    initial.run(4096, 0x5808)
    assert (initial.x[1], initial.x[2], initial.x[11]) == (0x1010, slots.STATE, 0)
    fail = clone(initial)
    fail.x[10] = 0
    check_exit(fail, fail.run(0x1010, HALT))

    def entry(j):
        return 0xC0000 + 32 * j

    for j in range(2, 824):
        initial.put(entry(j), TOP[j - 2] if j < 4 else NODE, 16)
        if j < 412:
            initial.put(entry(j) + 16, entry(2 * j) + (entry(2 * j + 1) << 32))
    initial.x[17:19] = entry(2), entry(3)
    initial.x[10] = 1
    initial.run(0x1010, SCAN, reply=table)
    assert initial.get(slots.STATE + 16, 16) == START
    assert [initial.get(4992 + 8 * i) for i in range(2)] == [
        slots.token(x) for x in TOP
    ]

    def run(events, start=0):
        vm = clone(initial)
        vm.x[25] = start
        rows = set()
        pairs = set()
        paid = 0
        for i, (loc, stage) in enumerate(events, start):
            salt = (START + i) % PERIOD
            q = 3 + (salt << 64) + (MESSAGES[0] << 192)
            choice = i % 2
            match = stage != "token"
            a = (
                (1 << 256) - 1
                if stage == "outside"
                else digest(loc, choice, different=not match)
            )
            seen = []

            def oracle(x):
                seen.append(x)
                return a

            vm.run(SCAN, SCAN + 4)
            end = vm.run(SCAN + 4, (HALT, SCAN, 0x1B48), reply=oracle)
            assert seen == [q] and vm.x[25] == i + 1
            if stage in ("outside", "token", "blocked"):
                if stage == "blocked":
                    assert loc[3] in rows or loc[2:] in pairs
                assert end != 0x1B48
            else:
                assert end == 0x1B48 and loc[3] not in rows and loc[2:] not in pairs
                paid += 1
                row, slot = loc[3], loc[2]
                expected = (
                    0x58000 + row,
                    0x59000 + 64 * row + slot // 8,
                    1 << (slot % 8),
                )
                assert tuple(vm.get(0x1910 + 8 * j) for j in range(3)) == expected
                assert vm.get(slots.STATE) == i + 1 and vm.get(slots.STATE + 8) == paid
                assert vm.get(slots.field(0), 16) == salt
                assert tuple(vm.get(4328 + 8 * j) for j in range(4)) == loc
                if stage >= 3:
                    owner_setup(vm, stage + 1, paid)
                # A return at this boundary can have arbitrary volatile registers,
                # a used request buffer and a new carry, PAD and cursor.
                vm.x = [0] + [slots.MASK - j for j in range(1, 32)]
                vm.x[2] = slots.STATE
                vm.x[10] = 0
                vm.mem[4096:4192] = b"\xa5" * 96
                for off in (32, 40, 56):
                    vm.put(slots.STATE + off, slots.MASK)
                if stage == 0:
                    rows.add(row)
                if stage == 1:
                    pairs.add((slot, row))
                end = vm.run(JOIN[stage], (HALT, SCAN))
            if i + 1 == 1 << 25 or paid == 26:
                check_exit(vm, end)
                assert i == start + len(events) - 1
            else:
                assert end == SCAN and vm.x[25] == i + 1
            assert vm.get(slots.STATE + 8) == paid
            assert [j for j in range(412) if vm.get(0x58000 + j, 1)] == sorted(rows)
            bits = sum(1 << (s + 512 * r) for s, r in pairs)
            assert vm.get(0x59000, 412 * 64) == bits
        return paid

    a = (11, 960, 511, 411)
    b = (8, 121, 0, 0)
    c = (9, 960, 7, 0)
    d = (1, 3, 8, 0)
    assert (
        run(
            [
                (a, "outside"),
                (b, "token"),
                (a, 0),
                ((1, 1, 1, 411), "blocked"),
                (b, 1),
                ((7, 222, 0, 0), "blocked"),
                (c, 2),
                (c, 4),
                (d, 3),
                (LEAVES, 5),
            ]
        )
        == 6
    )
    assert run([(b, 2)] * 26) == 26
    for stage, loc in ((3, b), (4, c), (5, a)):
        assert run([(loc, stage)] * 26) == 26
    for stage in ("outside", "token", 0, 1, 2, 3, 4, 5):
        loc = {4: c, 5: a}.get(stage, b)
        assert run([(loc, stage)], (1 << 25) - 1) == int(isinstance(stage, int))
    for stage in (0, 1):
        assert run([(a, stage), (a, "blocked")], (1 << 25) - 2) == 1
    for pc in JOIN:
        stop = clone(initial)
        stop.x[10] = 4
        check_exit(stop, stop.run(pc, HALT))
    print(
        "scan and dispatch tests passed for six tree returns, two exclusions and both exhaustion tests"
    )
    print(
        "eight paired HT3 prefixes and 26 consecutive owner launches at each height"
    )


def main():
    if not __debug__:
        raise SystemExit("Enable assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("keygen", type=Path)
    parser.add_argument("sign", type=Path)
    parser.add_argument("verifier", type=Path)
    parser.add_argument(
        "--retry-only", action="store_true", help="skip the two complete runs"
    )
    args = parser.parse_args()
    src = args.sign.read_text()
    tree_match(args.keygen.read_text(), src)
    control(src)
    returns(src)
    if not args.retry_only:
        honest(args.keygen.read_text(), src, args.verifier)


if __name__ == "__main__":
    main()
