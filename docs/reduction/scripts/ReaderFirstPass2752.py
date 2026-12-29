"""Local transition tests for the loaded signer, using synthetic child lists."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeSelection as tree
import Uniform2754WorkerThreeUpperInputs as judge


def examples(layer):
    # Exercise both accepted and refused draws with requested carry zero.
    result = {}
    base = 0
    for width in judge.buckets(layer):
        if width:
            for x in (base, base + width // 3, base + width - 1):
                result.setdefault(judge.screen(layer, judge.decode(layer, x)), x)
        base += width
        if len(result) == 2:
            return result[True], result[False]
    raise AssertionError("missing callback example")


def check(vm, k, side, accept, refuse, replies, pad, count, status):
    layer = k + 1 if k < 3 else 0
    with redirect_stdout(StringIO()):
        _, starts, _ = tree.test_layout(k, vm)
    seek, root, ctl = tree.SEEK[k], tree.frame(k, 1), vm.x[3]
    place = judge.PLACE if k < 4 else vm.get(ctl + 8)
    vm.put(4320, place)
    if k < 4:
        vm.put(ctl + 8, place >> judge.SHIFTS[layer - 1])
        vm.put(8200, vm.get(ctl + 8))
    for i, value in enumerate(judge.POS):
        vm.put(4328 + i * 8, value if k < 4 else (place & 511 if i == 0 else 0))
    vm.put(judge.STATE + 32, 0)
    vm.put(judge.STATE + 40, pad)
    vm.put(ctl + 16, count, 4)
    supplier, partner = starts[2 + side], starts[3 - side]
    j = 3 - side
    vm.put(root + 24, 2 * j + side, 4)
    vm.put(root + 28, partner + 32, 4)
    for c in (2, 3):
        vm.put(tree.frame(k, c) + 4, starts[c] + 32 * (4 - side), 4)
        for i in range(4 - side):
            p = starts[c] + 32 * i
            vm.put(p, 13 + (8 * c + i) * tree.shape(k, 1)[2])
            vm.put(p + 8, 0)
            vm.put(p + 24, 13, 4)
    live = (2, 3, 4, 6, 7, 26, 27, 28, 29, 30, 31)
    regs = [vm.x[r] for r in live]
    snapshot = [vm.mem[p:p + 32 * (4 - side)] for p in (supplier, partner)]
    seen = []
    for i, kind in enumerate(replies, 1):
        left, right = supplier + j * 32, partner + i * 32
        if side:
            left, right = right, left
        packet = (4 + (layer << 8) + (vm.get(4328 + 8 * layer) << 12)
                  + ((place >> judge.SHIFTS[layer]) << 64)
                  + (vm.get(left, 16) << 128) + (vm.get(right, 16) << 256))

        def reply(request):
            assert request == packet
            seen.append(request)
            return {"a": accept, "r": refuse, "s": judge.NX[layer]}[kind]

        # Run one full scan, callback and caller branch, stopping on re-entry.
        pc = vm.run(seek, seek + 24, limit=2)
        pc = vm.run(pc, (seek, tree.RETURN), reply=reply)
        assert len(seen) == i and len(set(seen)) == i
        assert vm.get(ctl + 16, 4) == count - i
        assert vm.get(judge.STATE + 40) == pad + replies[:i].count("r")
        assert vm.get(root + 24, 4) == 2 * j + side
        assert vm.get(root + 28, 4) == partner + 32 * (i + 1)
        assert [vm.x[r] for r in live] == regs
        assert vm.x[17:19] == [left, right]
        assert snapshot == [vm.mem[p:p + 32 * (4 - side)] for p in (supplier, partner)]
        if i < len(replies):
            assert vm.get(8200) == vm.get(ctl + 8)
            assert pc == seek and vm.x[10:13] == [8192, 64, 8256]
        else:
            assert pc == tree.RETURN and vm.x[10] == status


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    source = Path(__file__).resolve().parents[3] / "src" / "SignImage2752.lean"
    vm = judge.BankedImage(source.read_text())
    judge.check_tables(vm)
    cases = [("a", 13, 1, 1), ("s", 13, 1, 0), ("r", 13, 1, 4),
             ("ra", 12, 2, 1), ("sa", 13, 2, 1), ("rr", 12, 3, 4)]
    draws = [examples(i) for i in range(4)]
    for k in (0, 1, 2, 4, 5, 6):
        for side in (0, 1):
            for case in cases:
                check(vm, k, side, *draws[k + 1 if k < 3 else 0], *case)
    print("6 trees, 2 supplier sides, 6 sequences each passed")


if __name__ == "__main__":
    main()
