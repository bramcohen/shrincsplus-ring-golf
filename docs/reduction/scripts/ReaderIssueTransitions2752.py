"""R3 local transition checks on the 80-word capped image, using synthetic rows."""
from hashlib import sha256
from pathlib import Path
from struct import unpack
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeLogCap2752 as cap
import Uniform2754WorkerThreeLowerInputs as lower
from ReaderFirstPass2752 import judge, tree, examples

TARGET = "eb9d8170d58ff9752e434eea4de4a8845bdefaa05c47625c701eb69b5b951ce3"
ROWS = (0, 1, 2, 4, 5, 6)


def machine():
    src = Path(__file__).resolve().parents[3] / "src"
    vm = judge.BankedImage((src / "SignImage2752.lean").read_text())
    for name in ("SignLogCode2752", "SignLogImage2752"):
        path = src / (name + ".lean")
        if path.exists():
            code = cap.slots.literal(path.read_text(), 32)
            vm.ops = unpack("<8006I", code)
            if sha256(code).hexdigest() == "955d7e95a00bbb87c045ea7448fe2069c636a1e6f1a8fcae43256b5a23a025b5":
                cap.propose(vm)
            else:
                assert sha256(code).hexdigest() == TARGET
            judge.check_tables(vm)
            return vm
    raise RuntimeError("no log image")


def check(vm, k, side, yes, no, seq, pad, count, status):
    row = k if k < 3 else k - 1
    layer = k + 1 if k < 3 else 0
    caller = (0x1f74, 0x1e10, 0x1c88, 0x7190, 0x7248, 0x7300)[row]
    place = judge.PLACE if k < 3 else (0, 960 << 9, (960 << 9) + (312 << 28))[row - 3]
    ctl = 0xb2000 if k < 3 else 0x100000
    seek = tree.SEEK[k]
    vm.reset()
    vm.x[1] = caller
    vm.x[11] = place >> judge.SHIFTS[layer - 1] if k < 3 else place
    vm.put(4320, place)
    for i, value in enumerate(judge.POS):
        vm.put(4328 + i * 8, value if k < 3 else (place & 511 if i == 0 else 0))
    vm.put(ctl, caller)
    vm.put(ctl + 8, vm.x[11])
    vm.run(tree.BEGIN[k], seek, limit=300000)
    root = vm.x[6]
    assert vm.x[4] == root and vm.x[3] == ctl and vm.x[26] == vm.x[7] == 0
    vm.put(judge.STATE + 32, 0)
    vm.put(judge.STATE + 40, pad)
    vm.put(ctl + 16, count, 4)
    assert vm.get(8200) == vm.get(ctl + 8)
    starts = [vm.get(root + 64 * i, 4) for i in (1, 2)]
    supplier, partner = starts[side], starts[1 - side]
    mod = vm.get(root + cap.ht.MOD, 4)
    # Skip one already consumed partner. A continuing final skip checks the null tail.
    j = 3 if status is not None else 3 - side
    sizes = [j + 1 if b == side else j + side for b in range(2)]
    vm.put(root + 24, 2 * j + side, 4)
    vm.put(root + 28, partner + 28, 4)
    for b, start in enumerate(starts):
        frame = root + 64 * (1 + b)
        size = sizes[b]
        head = vm.get(frame + 8, 4) + 4 * 13
        vm.put(head, start, 4)
        vm.put(frame + 4, start + 32 * size, 4)
        for i in range(size):
            ptr = start + 32 * i
            vm.put(ptr, 13 + (8 * (2 + b) + i) * mod, 16)
            vm.put(ptr + 24, 13, 4)
            vm.put(ptr + 28, ptr + 32 if i + 1 < size else 0, 4)
    live = (2, 3, 4, 6, 7, 26, 27, 28, 29, 30, 31)
    regs = [vm.x[r] for r in live]

    def records():
        return [vm.mem[s:s + 32 * sizes[b]] for b, s in enumerate(starts)]

    snapshot = records()
    seen = []
    for i, kind in enumerate(seq, 1):
        left, right = supplier + j * 32, partner + i * 32
        if side:
            left, right = right, left
        packet = (4 + (layer << 8) + (vm.get(4328 + 8 * layer) << 12)
                  + ((place >> judge.SHIFTS[layer]) << 64)
                  + (vm.get(left, 16) << 128) + (vm.get(right, 16) << 256))

        def reply(q):
            assert q == packet
            seen.append(q)
            return {"a": yes, "r": no, "s": judge.NX[layer]}[kind]

        pc = vm.run(seek, seek + 24, limit=2)
        pc = vm.run(pc, (seek, caller), reply=reply)
        assert len(seen) == i and len(set(seen)) == i
        assert vm.get(ctl + 16, 4) == count - i
        assert vm.get(judge.STATE + 40) == pad + seq[:i].count("r")
        assert vm.get(root + 24, 4) == 2 * j + side
        assert vm.get(root + 28, 4) == partner + 32 * i + 28
        assert [vm.x[r] for r in live] == regs
        assert vm.x[17:19] == [left, right]
        assert snapshot == records()
        if i < len(seq) or status is None:
            assert pc == seek and vm.x[10:13] == [8192, 64, 8256]
            assert vm.get(8200) == vm.get(ctl + 8)
        else:
            assert pc == caller and vm.x[10] == status

    if status is None:
        assert vm.get(vm.get(root + 28, 4), 4) == 0
        pc = vm.run(seek, seek + 24, limit=2)
        vm.run(pc, seek, limit=80)
        assert vm.get(root + 24, 4) == 2 * j + side + 1
        assert vm.get(root + 28, 4) == 0
        assert snapshot == records()


def walk(vm, k):
    n = tree.SIZE[k] if k < 3 else 1 << k
    ctl = 0xb2000 if k < 3 else 0x100000
    position = (0x35, 0x24, 0x13, 0, 0, 960 << 9, (960 << 9) + (312 << 28))[k]
    vm.reset()
    vm.x[1] = tree.RETURN
    vm.x[11] = position
    vm.put(ctl, tree.RETURN)
    vm.put(ctl + 8, position)
    vm.put(4320, position)
    vm.put(5120, 3, 1)
    vm.put(5121, 4, 1)
    if k >= 4:
        vm.mem[0x80000:0x100000] = bytes(0x80000)
    vm.run(tree.BEGIN[k], tree.SEEK[k], limit=300000)
    starts = {j: vm.get(tree.frame(k, j), 4) for j in range(1, 2 * n)}
    return tree.single_walk(k, vm, n, starts, position)


def ordinary(vm, k, side):
    """Resume a below-root row with a skipped partner and one last match."""
    seek = tree.SEEK[k]
    vm.reset()
    vm.x[1] = tree.RETURN
    ctl = 0xb2000 if k < 3 else 0x100000
    vm.put(ctl, tree.RETURN)
    vm.put(ctl + 8, 0)
    vm.put(4320, 0)
    vm.run(tree.BEGIN[k], seek, limit=300000)
    node = tree.frame(k, 4)
    vm.x[4] = node
    mod = vm.get(node + 12, 4)
    assert mod >= 2
    children = [tree.frame(k, 8 + b) for b in (0, 1)]
    j = 3 - side
    ptrs = []
    for b, child in enumerate(children):
        start = vm.get(child, 4)
        size = j + 1 if b == side else j + side
        vm.put(child + 4, start + 32 * size, 4)
        for i in range(size):
            slot = start + 32 * i
            tag = int(i != 1)
            vm.put(slot, (8 * (b + 1) + i) * mod + tag, 16)
            vm.put(slot + 24, tag, 4)
        ptrs.append(slot)
    partner = vm.get(children[1 - side], 4)
    vm.put(node + 24, 2 * j + side, 4)
    vm.put(node + 28, partner + 32, 4)
    # One record already committed, distinct from the next one.
    start = vm.get(node, 4)
    vm.put(start, 42, 16)
    vm.put(start + 28, 0, 4)
    dest = start + 32
    vm.put(node + 4, dest, 4)
    expected = tree.pair(vm.get(node + 32), vm.get(8200),
                         vm.get(ptrs[0], 16), vm.get(ptrs[1], 16))
    calls = []

    def reply(q):
        calls.append(q)
        return tree.fixture(q)

    vm.run(seek, seek + 72, reply=reply)
    assert calls == [expected]
    assert vm.get(dest, 16) == tree.project(tree.fixture(expected), 120)
    assert [vm.get(dest + off, 4) for off in (16, 20)] == ptrs
    assert vm.get(node + 4, 4) == dest + 32
    assert vm.get(node + 28, 4) == partner + 96
    assert vm.get(dest + 28, 4) == vm.get(start + 28, 4) == vm.x[26] == 0
    # Demand another output at this frame. The saved one-past pointer
    # must take the advance path without reading a partner.
    pc = vm.run(seek, seek + 4, limit=2)
    vm.run(pc, seek, limit=80)
    assert vm.get(node + 24, 4) == 2 * j + side + 1
    assert vm.get(node + 28, 4) == 0


def owner_menu(vm, d):
    """Run every old-width ticket for one isolated owner with zero row-two inputs."""
    p, owner, _, _ = lower.sample(d)
    source = [0] * (8 << d)
    roots, saved = lower.menu(d, source)
    vm.reset()
    vm.x[26] = 1 << d
    base = lower.BASE + owner * lower.STRIDE
    vm.mem[base:base + lower.STRIDE] = bytes([0xa5]) * lower.STRIDE
    vm.mem[lower.CACHE:lower.CACHE + 32 * len(source)] = bytes(32 * len(source))
    vm.run(0x6d8c, 0x7164)
    assert all(vm.get(base + 64 * i + 56) == 0 for i in range(70))
    vm.put(5120, 3 + 256 * 4, 2)
    vm.put(8200, p)
    vm.put(4320, p)
    for i, (value, left, right, events) in enumerate(roots):
        dest = 0x140000 + 32 * i
        vm.reset()
        vm.x[1] = tree.RETURN
        vm.x[8] = dest
        vm.x[10:15] = [8192, 64, 8256, 32 * i, owner]
        lower.compare(vm, 0x6da8, tree.RETURN, events)
        assert vm.get(8200) == p
        assert vm.get(dest, 16) == value == vm.x[15] + (vm.x[16] << 64)
        assert vm.get(dest + 16) == left + (right << 32)
    for key in range(70):
        slot = base + 64 * key
        if key in saved:
            values, links = saved[key]
            assert vm.get(slot + 56) == 131
            assert vm.get(slot, 24) == values[0]
            assert vm.get(slot + 24, 24) == values[4 if key < 20 else 3]
            assert vm.get(slot + 48, 4 if key < 20 else 8) == links
        else:
            assert vm.get(slot + 56) == 0
    return sum(len(events) for *_, events in roots)


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    vm = machine()
    for row in range(6):
        cap.indexed(vm, row)
    print("first walks", [walk(vm, k) for k in ROWS])
    cases = [
        ("a", 13, 1, 1), ("s", 13, 1, 0), ("r", 13, 1, 0),
        ("ra", 12, 2, 1), ("sa", 13, 2, 1), ("rr", 12, 3, 0),
        ("ss", 0, 3, None),
    ]
    draws = [examples(i) for i in range(4)]
    for k in ROWS:
        for side in (0, 1):
            for case in cases:
                check(vm, k, side, *draws[k + 1 if k < 3 else 0], *case)
    for k in ROWS:
        for side in (0, 1):
            ordinary(vm, k, side)
    print("84 installed callback cases passed, 12 ordinary resumes passed, owner menu calls", [owner_menu(vm, d) for d in (4, 5, 6)])


if __name__ == "__main__":
    main()
