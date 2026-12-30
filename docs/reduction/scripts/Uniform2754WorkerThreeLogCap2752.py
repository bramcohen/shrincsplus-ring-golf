"""Assemble a bounded signer in memory and check the paper's arithmetic.

No image, generator, or Lean source is rewritten. Run with Python 3.11+ -IB.
The --words option prints the proposed substitutions, in PC order.
"""
import argparse
from fractions import Fraction as Q
from hashlib import sha256
import json
from math import comb
from pathlib import Path
from struct import pack
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parents[2] / "generators"), str(HERE.parents[2] / "tools")]
import ht3_image_2752 as ht
import Uniform2754WorkerThreeLogTail2752 as tail
from Uniform2754WorkerThreeLogTail2752 import slots, visit

START = 0x3BD4
SLOTS = 15
STRIDE = 1 << 21
TREES = tail.TREES


def helper():
    a = ht.Asm()
    a.label("resume")
    a.lwu(4, 2, 8)
    a.li(26, tail.N)
    a.slli(4, 4, 21)
    a.sub(26, 26, 4)
    a.jalr(0, 3)

    a.label("init")
    a.li(26, 0)
    a.lwu(8, 6, ht.LEFT)
    a.lwu(9, 8, ht.LIMIT)
    a.lwu(8, 8, ht.LIMIT + 64)
    a.li(13, 64)
    a.label("clear")
    a.sd(0, 9)
    a.sd(0, 8)
    a.addi(9, 9, 8)
    a.addi(8, 8, 8)
    a.addi(13, 13, -1)
    a.bne(13, 0, "clear")
    a.jalr(0, 1)

    a.label("scan")
    a.lwu(21, 20, ht.LABEL)
    a.beq(4, 6, "root")
    a.jalr(0, 1)
    a.label("root")
    a.lwu(23, 4, ht.CUR)
    a.bne(23, 0, "next")
    a.lwu(23, 8, ht.LIMIT)
    a.slli(21, 21, 2)
    a.add(23, 23, 21)
    a.label("next")
    a.lwu(16, 23)
    a.bne(16, 0, "pair")
    a.jalr(0, 1, 48)  # advance
    a.label("pair")
    a.addi(23, 16, ht.TWIN)
    a.sw(23, 4, ht.CUR)
    a.addi(16, 16, 32)
    a.jalr(0, 1, 20)  # existing operand orientation

    a.label("append")
    a.lwu(9, 4, ht.PARENT)
    a.beq(9, 6, "child")
    a.lwu(16, 4, ht.START)
    a.jalr(0, 1)
    a.label("child")
    a.lwu(18, 4, ht.LIMIT)
    a.slli(19, 16, 2)
    a.add(18, 18, 19)
    a.li(17, 256)
    a.lwu(16, 18)
    a.label("chain")
    a.beq(16, 0, "insert")
    a.ld(19, 16)
    a.bne(19, 13, "later")
    a.ld(19, 16, 8)
    a.beq(19, 15, "miss")
    a.label("later")
    a.addi(17, 17, -1)
    a.beq(17, 0, "miss")
    a.addi(18, 16, ht.TWIN)
    a.lwu(16, 16, ht.TWIN)
    a.jump("chain")
    a.label("insert")
    a.sw(8, 18)
    a.jalr(0, 1, 44)  # saved. The old code has already zeroed TWIN.
    a.label("miss")
    a.jalr(0, 1, 624)
    return a.finish(), {k: START + pc for k, pc in a.labels.items()}


def propose(vm, show=False):
    old = vm.ops
    code = list(old)
    words, labels = helper()
    assert START + 4 * len(words) <= 0x3D20

    def index(pc):
        assert pc % 4 == 0 and 4096 <= pc < 4096 + 4 * len(code)
        return (pc - 4096) // 4

    def jump(pc, rd, dest):
        a = ht.Asm()
        a.jump("dest", rd)
        a.labels["dest"] = dest - pc
        code[index(pc)] = a.finish()[0]

    code[index(START):index(START) + len(words)] = words
    assert old[index(0x11D8)] == 0x02000D37 and old[index(0x1454)] == 0x01A00393
    jump(0x11D8, 3, labels["resume"])
    code[index(0x1454)] = 0x00F00393
    for lo, partner, twin, end in TREES:
        init = partner - 0xAC
        assert lo < init < partner < twin and end - 12 == twin + 624
        assert old[index(init)] == 0x00000D13
        assert old[index(partner - 4)] == 0x018A6A83
        assert old[index(twin - 4)] == 0x00026803
        assert old[index(twin + 68)] == 0x00039A63
        assert old[index(end - 12)] == 0x00000513
        jump(init, 1, labels["init"])
        jump(partner - 4, 1, labels["scan"])
        jump(twin - 4, 1, labels["append"])
        jump(twin + 68, 0, end - 12)
    assert len(code) == len(old)
    changes = [(4096 + 4 * i, x, y) for i, (x, y) in enumerate(zip(old, code)) if x != y]
    print("helper", len(words), "words", {k: hex(labels[k]) for k in ("resume", "init", "scan", "append")})
    digest = sha256(pack("<8006I", *code)).hexdigest()
    assert len(changes) == 80 and digest == "eb9d8170d58ff9752e434eea4de4a8845bdefaa05c47625c701eb69b5b951ce3"
    print("candidate", len(changes), "changes", digest)
    if show:
        for pc, before, after in changes:
            print("%04x  %08x  %08x" % (pc, before, after))
    vm.ops = tuple(code)
    return labels


def checked_frames(vm, i, partner):
    """Run the actual frame initialization twice, with dirty lists on re-entry."""
    cap_pc = tail.SITES[(i + 3) % 6][1]
    heads = []
    for _ in range(2):
        for addr in heads:
            vm.mem[addr:addr + 512] = bytes([0xA5]) * 512
        vm.reset()
        vm.x[3] = 0xB2000 if i < 3 else 0x100000
        vm.run(cap_pc, partner - 0x9C, limit=300000)
        root = vm.x[6]
        assert vm.x[4] == root and vm.x[7] == vm.x[26] == 0
        assert vm.x[27] == 131
        heads = [vm.get(root + off + ht.LIMIT, 4) for off in (64, 128)]
        assert all(vm.get(q, 512) == 0 for q in heads)
    return root


def indexed(vm, i):
    lo, partner, twin, end = TREES[i]
    root = checked_frames(vm, i, partner)
    mod = vm.get(root + ht.MOD, 4)
    assert mod == (124, 78, 90, 128, 128, 128)[i]
    left = vm.get(root + ht.LEFT, 4)
    assert left == root + 64
    seek, resume, offer = partner - 0x9C, partner - 0x54, twin + 0x194
    miss = end - 12

    def append(side, value, cut=False):
        frame = left + 64 * side
        addr = vm.get(frame + ht.END, 4)
        assert addr < vm.get(frame + ht.LIMIT, 4)
        vm.x[4], vm.x[8] = frame, addr
        vm.x[13], vm.x[15] = value % (1 << 64), value >> 64
        vm.x[16] = (value % (1 << 120)) % mod
        vm.put(addr, value, 16)
        vm.put(addr + ht.LABEL, vm.x[16])
        stop = vm.run(twin - 4, (twin + 52, miss))
        assert stop == (miss if cut else twin + 52)
        assert vm.get(frame + ht.END, 4) == addr + (0 if cut else 32)
        return addr

    # Compare every returned ordered pair with the alternating square.
    children = [[], []]
    for j in range(29):
        for side in range(2):
            label = (5 * j + side) % 7
            value = (2 * j + side + 1) * mod + label
            node = append(side, value)
            children[side].append((label, node))
            expected = []
            for key, ptr in children[1 - side]:
                if key == label:
                    expected.append((ptr, node) if side else (node, ptr))
            actual = []
            pc = resume
            while vm.run(pc, (seek, offer)) == offer:
                actual.append(tuple(vm.x[17:19]))
                assert len(actual) <= len(expected)
                vm.run(seek, seek + 24)
                pc = seek + 24
            assert actual == expected
            assert vm.get(root + ht.CUR, 4) == 0
            assert vm.get(root + ht.STEP, 4) == 2 * j + side + 1
    append(0, mod, True)

    # Equal low words, distinct full values, highest possible bucket.
    checked_frames(vm, i, partner)
    for j in range(256):
        append(1, (j << 64) * mod + mod - 1)
    append(1, (256 << 64) * mod + mod - 1, True)
    assert vm.run(twin + 68, miss) == miss
    assert vm.ops[(lo - 4096) // 4] & 127 == 55


def exercise(vm):
    for site, p in enumerate(tail.PLACES):
        for paid in range(1, SLOTS + 1):
            for start in (paid - 1, tail.N - paid * STRIDE - 1):
                tail.refused(vm, site, p, paid, start, SLOTS, STRIDE)
    for i in range(len(TREES)):
        indexed(vm, i)
    print("checked resume, expiry, fresh and stale heads, pair order, duplicates, 256/257")


def cost(vm, rows):
    # The unchanged startup contains the only remaining completion/batch walk.
    lo, _, _, hi = tail.TOP
    assert tail.plain(vm, lo, hi) == 404
    assert tail.plain(vm, hi, 0x621C) == 307
    c, p = rows[6][2:]
    heads = 35 * 100000 + 412 * (1000 + 22 * 80 * 320)
    assert heads + 130 * (35 * 13 + 412 * 22 * 54) + 10**7 < 350000000
    setup = 58 * p + 404 * (24 * c + 6) + 260 * c + 350000000
    assert setup <= 4500000000

    # Fixed rows, menu chains, paths and half-decoders.
    rom = vm.mem[-712:][:46]
    ring = []
    for h in range(4, 7):
        sizes = [min(2049, 1 << (j + h + 1)) for j in range(2, 46)]
        calls = sum(n * (1 + (35 if j == 45 else rom[j])) for j, n in enumerate(sizes, 2))
        ring.append(calls)
        assert 161 * sum(sizes) + 38 * (calls - sum(sizes)) + 130 * calls + 200000 < 150000000
    assert ring == [780143, 793974, 807293]
    assert tail.plain(vm, 0x6A8C, 0x6CF8) == 161
    assert tail.plain(vm, 0x6C30, 0x6CBC) == 38
    menu = (tail.plain(vm, 0x6DA8, 0x7028) + tail.plain(vm, 0x6E00, 0x6F60)
            + 130 + 6 * (tail.plain(vm, 0x7028, 0x70D8)
                         + 7 * tail.plain(vm, 0x70D8, 0x7150) + 5 + 8 * 130))
    assert menu <= 9000
    assert 4 * 14 * 65536 + 6058 + 80441 + 10**6 < 16000000

    # Maximize the list and deeper-pair totals independently over the owner widths.
    offers = sum(tail.EXT)
    deep, entries = [], []
    for owner in rows[3:6]:
        group = [owner, *rows[:3]]
        top = 2 * sum(r[1] for r in group)
        assert top == 88616
        entries.append(sum(r[2] for r in group))
        deep.append(sum(r[3] - r[1]**2 for r in group))
    assert max(entries) == 364428 and max(deep) == 92471050
    assert max(16 * 616, 32 * 274, 64 * 211) == 13504
    for start, partner, twin, end in TREES:
        assert tail.plain(vm, start, partner - 0x9C) < 280
        assert tail.plain(vm, partner + 104, twin + 68) < 156
        assert (end - 12) - (twin + 0x194) <= 56 * 4
    for base in (0x20EC, 0x2648, 0x2C10, 0x316C):
        assert tail.plain(vm, base, base + 76 * 4) == 91
    assert 56 + 56 + 91 + 130 <= 336
    bill = (460817120 + 150000000 + 13504 * 9000 + 11 * max(deep)
            + 2560 * top + 1024 * max(entries) + 336 * offers + 16000000)
    assert bill <= 4000000000
    print("startup, menu per call, paid, offers cap", setup, menu, bill, SLOTS * offers)
    ceiling = max(4500000000 + 600 * (tail.N - max(k - 1, 0) * STRIDE)
                  + 4000000000 * k + 1000000 for k in range(SLOTS + 1))
    assert ceiling < tail.LIMIT
    print("cycle ceiling, spare", ceiling, tail.LIMIT - ceiling)


def exhaustion(rows):
    sr, odds, new, _ = tail.strict()
    added = []
    for i, (mod, c, _, _) in enumerate([rows[3], *rows[:3]]):
        delta = 2 * mod * tail.upper(1 + Q(1, mod) + Q(1, 2**120), c) / 2**257
        assert new[i] + delta < tail.B[i]
        added.append(delta)
    print("bucket overflow (bits)", *map(tail.bits, added))
    rates = [a + b for a, b in zip(new, added)]
    tail.prices(sr, odds, rates)
    a, v = Q(123456, 10**10), Q(98704, 10**18)
    assert tail.ACC - (SLOTS - 1) * tail.LAST >= a and tail.ACC * sum(rates) <= v
    paid = (v / a)**SLOTS
    total = paid
    bits = []
    for j in range(SLOTS):
        n = tail.N - j * STRIDE
        prior = min(tail.N, n + STRIDE)
        risk = comb(prior, j) * v**j * tail.upper(1 - a, n - j)
        total += risk
        bits.append(tail.bits(risk))
    assert total * 2**395 < Q(41152, 10**6)
    print("paid, individual scan bounds (bits)", tail.bits(paid), *bits)
    print("total / target, upper trillionths", tail.ceil(total * 2**395 * 10**12))


def replay(runner, old, new, payload):
    """The public runner supplies its default test key and message."""
    from check_verifier_image import Model
    kg = visit.Keygen(tail.source("KeygenImage2752")).ops
    with TemporaryDirectory() as d:
        path = Path(d)

        def run(kind, code, data, name):
            (path / "code").write_bytes(pack(f"<{len(code)}I", *code))
            (path / "data").write_bytes(data)
            result = json.loads(subprocess.check_output(
                [str(runner.resolve()), kind, "code", "data", "--out", name], cwd=path))
            assert result["reason"] == "success"
            print(name, result["steps"], result["cycles"], result["compressions"])
            return (path / name).read_bytes(), result["compressions"]

        pk, _ = run("keygen", kg, b"", "public")
        sig, count = run("sign", old, payload, "installed")
        assert run("sign", new, payload, "proposed") == (sig, count)
        assert len(sig) == 2752 and len(pk) == 16
        model = Model()
        assert model.run(bytes(range(32, 64)), sig, int.from_bytes(pk, "little"))
        print("same signature accepted by the Python model", sha256(sig).hexdigest())


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--words", action="store_true", help="print PC, original word, proposed word")
    parser.add_argument("--runner", type=Path, help="compiled tools/rv-run.cpp for the public fixture")
    args = parser.parse_args()
    vm = tail.machine()
    old = vm.ops
    rows = tail.frames(vm)
    propose(vm, args.words)
    exercise(vm)
    cost(vm, rows)
    exhaustion(rows)
    if args.runner:
        replay(args.runner, old, vm.ops, bytes(vm.mem[slots.ROM:]))


if __name__ == "__main__":
    main()
