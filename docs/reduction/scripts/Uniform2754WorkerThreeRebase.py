"""Check owner selection under a changed row-two bank on the public sign image.

All tables and initial states are synthetic. Pass SignImage2752.lean as the
only argument. The counter and control exits are read from the image.
"""
import argparse
from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeLowerInputs as lower
import Uniform2754WorkerThreeSelection as tree
import Uniform2754WorkerThreeSignerSlots as slots
import Uniform2754WorkerThreeSignerVisit as visit
import Uniform2754WorkerThreeUpperInputs as upper

MASK = (1 << 128) - 1
CARRY = 8267


def inverse(x, y):
    i = x * x + y if x > y else y * y + y + x
    assert lower.rank(i) == (x, y)
    return i


def setup(src):
    vm = slots.Image(src)
    vm.run(0x10EC, 0x1154, limit=120000)
    assert not upper.screen(0, upper.decode(0, 0))
    assert upper.screen(0, upper.decode(0, visit.DRAWS[0]))
    return vm


def data(d, other):
    loc = (423, 960 if d >= 5 else 957, 339, 312 if d == 6 else 311)
    p = sum(l << u for l, u in zip(loc, (0, 9, 19, 28), strict=True))
    bank = [
        (((i + 1) << 8) + (128 + i % 3) * (1 << 121)) if other else 0
        for i in range(8 << d)
    ]
    return p, loc, bank


def selected(vm, d, pair):
    slots_used = {}
    marks = set()

    def descend(j, ptr):
        start = vm.get(tree.frame(d, j), 4)
        n = 1 << d
        idx = (ptr - start) // 32
        assert ptr == start + 32 * idx and 0 <= idx < tree.shape(d, j)[1]
        assert vm.get(ptr + 28, 4) == 0
        slots_used[j] = (idx, ptr, vm.get(ptr, 16))
        for a in range(2):
            q = vm.get(ptr + 16 + 4 * a, 4)
            if j < n:
                descend(2 * j + a, q)
                continue
            o = j - n
            base = 0x80000 + 8192 * o
            h = lower.rank(idx)[a]
            assert q == base + 64 * (20 + 25 * a + h)
            marks.add((0, 2 * o + a, h))
            for b, i in enumerate(lower.rank(h)):
                t = vm.get(q + 48 + 4 * b, 4)
                assert t == base + 64 * (5 * (2 * a + b) + i)
                assert vm.get(t + 48, 4) == i
                marks.add((1, 4 * o + 2 * a + b, i))

    for j, ptr in enumerate(pair, 2):
        descend(j, ptr)
    assert len(slots_used) == 2 * (1 << d) - 2
    assert len(marks) == 6 * (1 << d) and any(j and i for j, _, i in marks)
    return slots_used, marks


def run(vm, d, mode, other, marks, upper_table):
    vm = visit.clone(vm)
    vm.reset()
    p, loc, bank = data(d, other)
    vm.put(4320, p)
    for i, f in enumerate(loc):
        vm.put(4328 + 8 * i, f)
    vm.put(4376, d)
    vm.put(slots.STATE + 32, CARRY)
    for i, x in enumerate(bank):
        vm.put(0x44000 + 32 * i, x, 24)
    for j in (0, 1):
        vm.put(5184 + 8 * j + 6, 7 if other else 0, 1)
    # The scan normally writes the one-based paid slot before owner launch.
    # Opposite parities preserve the two stale storage patterns.
    paid = 1 if other else 26
    vm.put(slots.STATE + 8, paid)
    visit.owner_setup(vm, d, paid)
    calls = []
    roots = Counter()
    labels = {}
    changed = set()
    merged = []
    draws = []
    seen = {}
    bank_checks = 0

    def ring(q):
        nonlocal bank_checks
        j, i, e = (q >> 90) & 63, (q >> 78) & 4095, ((q >> 72) & 63) - 1
        nonce = (q >> 96) & ((1 << 32) - 1)
        x, y = q >> 383, (q >> 254) & ((1 << 129) - 1)
        assert j in (0, 1) and 0 <= e <= 7
        assert q == lower.record(p, j, i, e, x, y, nonce)
        if e == 7 and j:
            assert [x, y] == bank[2 * i : 2 * i + 2]
            k = nonce
            bank_checks += 1
        elif e == 7:
            assert not nonce
            k = inverse(x % 32, y % 32)
            for a, v in enumerate((x, y)):
                assert v == labels[1, 2 * i + a, lower.rank(k)[a], 0]
        else:
            assert not nonce and not y
            k = x % 32
            assert x == labels[j, i, k, e + 1]
        # Distinguish all indices within a site by the low five bits.
        u = k + 32 * (e + 8 * (i + 256 * j))
        if (j, i, k) in marks and (j or e > 0):
            changed.add((j, i, k, e))
            u += 1 << 97
        a = u + ((128 + (i + e) % 3) << 128)
        key = j, i, k, e
        assert key not in labels
        labels[key] = tree.project(a, 121)
        calls.append(("ring", key))
        return a

    def tip(q):
        z = (q >> 112) & 63
        x = ((q >> 128) & MASK) + (((q >> 40) & 1) << 128)
        y = ((q >> 256) & MASK) + (((q >> 41) & 1) << 128)
        assert q == tree.pair(1280, p + (z << 48), x, y)
        i = inverse(x % 32, y % 32)
        assert i == roots[z]
        roots[z] += 1
        for a, v in enumerate((x, y)):
            assert v == labels[0, 2 * z + a, lower.rank(i)[a], 0]
        # Delay the first match until entry four at the leftmost tip.
        # In one case make the first two discarded values identical.
        t = 0 if mode == "veto" and z == 0 and i == 1 else i
        residue = min(t, 4) if z == 0 else (4 if z == 1 else 0)
        a = residue + (t << 12) + (z << 28) + (129 << 128)
        calls.append(("tip", q, tree.project(a, 120)))
        return a + ((1 << 120) if marks else 0)

    def reply(q):
        if q & 255 == 231:
            a = ring(q)
        elif q & 4095 == 1280:
            a = tip(q)
        elif q & 4095 == 1536:
            merged.append(q)
            if not other and q not in upper_table:
                upper_table[q] = (len(merged) << 12) + (128 << 128)
            a = upper_table[q]
            calls.append(("join", q, a))
        else:
            assert q & 4095 == 4 and (q >> 12) & 511 == loc[0]
            assert (q >> 64) & slots.MASK == p // 512
            draws.append(q)
            assert len(set(draws)) == len(draws)
            if not other:
                rank = visit.DRAWS[0] if mode != "stop" and len(draws) == 3 else 0
                upper_table[q] = upper.NX[0] * CARRY + rank
            a = upper_table[q]
            calls.append(("offer", q, a))
        assert seen.setdefault(q, a) == a
        return a

    # Stop immediately after each callback HASH, before testing its answer.
    pc = tree.SEEK[d]
    end = visit.JOIN[d - 1]
    cuts = []
    while vm.run(pc, (0x2134, end), reply=reply, limit=3000000) != end:
        assert len(draws) == len(cuts) + 1 <= 14
        assert vm.get(0x4040, 32) == upper_table[draws[-1]]
        assert vm.get(slots.STATE + 40) == len(cuts)
        assert vm.get(0x100010, 4) == 722181 - len(draws)
        assert vm.x[26] == int(mode == "veto")
        left, right = vm.x[17:19]
        assert [vm.get(a, 16) for a in (left, right)] == [
            (draws[-1] >> u) & MASK for u in (128, 256)
        ]
        cuts.append((len(calls), left, right))
        pc = vm.run(0x2134, 0x2138, limit=2)
    assert len(cuts) == len(draws)
    status = vm.x[10]
    assert status == {"ok": 1, "veto": 0, "stop": 4}[mode]
    assert len(draws) == (14 if mode == "stop" else 3)
    assert vm.get(slots.STATE + 40) == (14 if mode == "stop" else 2)
    assert vm.get(0x100010, 4) == 722181 - len(draws)
    assert roots[0] >= 5 and len(roots) == 1 << d
    assert bank_checks == sum(1 for j, _, _, e in labels if j and e == 7)
    if mode != "stop":
        digits = upper.decode(0, visit.DRAWS[0])
        assert [vm.get(upper.DIGITS + 8 * i) for i in range(len(digits))] == digits
    if marks:
        assert len(changed) == 46 << d
    chosen = selected(vm, d, vm.x[17:19]) if status == 1 else None
    # Compare every completed entry, including twins and unused pointers.
    entries = []
    for j in range(2, 2 << d):
        f = tree.frame(d, j)
        a, b = vm.get(f, 4), vm.get(f + 4, 4)
        assert a <= b and (b - a) % 32 == 0
        entries.append(bytes(vm.mem[a:b]))
    return (calls, draws, entries, chosen, cuts), seen, labels, bank_checks


def check(vm, d, mode):
    table = {}
    original, s0, l0, n = run(vm, d, mode, False, set(), table)
    rebased, s1, l1, n1 = run(vm, d, mode, True, set(), table)
    assert original == rebased and l0 == l1 and n1 == n
    assert len(s0.keys() - s1.keys()) == len(s1.keys() - s0.keys()) == n
    for q, a in s0.items():
        if q in s1:
            assert s1[q] == a
        else:
            assert q & 255 == 231 and q >> 254 == 0
            i = q >> 78 & 4095
            x, y = data(d, True)[2][2 * i : 2 * i + 2]
            assert a == s1[q + (x << 383) + (y << 254)]
    changed = 0
    if mode == "ok":
        varied, _, l2, n2 = run(vm, d, mode, True, original[3][1], table)
        assert varied == original and n2 == n
        changed = sum(l2[k] != v for k, v in l0.items())
        assert changed == 46 << d
    print(
        "depth",
        d,
        mode,
        "calls",
        len(original[0]),
        "quarter swaps",
        n,
        "changed labels",
        changed,
    )


def main():
    if not __debug__:
        raise SystemExit("Enable assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sign", type=Path)
    vm = setup(parser.parse_args().sign.read_text())
    for d in (4, 5, 6):
        for mode in ("ok", "veto", "stop"):
            check(vm, d, mode)


if __name__ == "__main__":
    main()
