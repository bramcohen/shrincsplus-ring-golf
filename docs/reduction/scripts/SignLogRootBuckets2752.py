"""Replay HT2 label, append and scan instructions against an ordered list model."""
from pathlib import Path
from struct import unpack
import sys

HERE = Path(__file__).resolve().parent
SRC = HERE.parents[2] / "src"
sys.path.insert(0, str(HERE))
import Uniform2754WorkerThreeLogCap2752 as cap


def check():
    vm = cap.slots.Image((SRC / "SignImage2752.lean").read_text())
    image = (SRC / "SignLogCode2752.lean").read_text()
    vm.ops = unpack("<8006I", cap.slots.literal(image, 32))
    words, _ = cap.helper()
    start = (0x3BD4 - 4096) // 4
    assert tuple(words) == vm.ops[start:start + len(words)]

    def word(address):
        return vm.get(address, 4)

    root = cap.checked_frames(vm, 2, 0x4FC8)
    assert word(root + 12) == 90
    children = [root + 64, root + 128]
    heads = [word(frame + 8) for frame in children]
    assert heads == [0x115D80, 0x1D6FE0]
    for frame, head in zip(children, heads):
        assert word(frame + 12) == 512 and head - word(frame) == 32 * 10988
        vm.put(head + 512, 0x12345678, 4)
    vm.reset()
    vm.x[3] = 0xB2000
    vm.run(0x4D2C, 0x4F2C, limit=300000)
    assert all(vm.get(p, 512) == 0 and word(p + 512) == 0x12345678 for p in heads)

    buckets = [[[] for _ in range(90)] for _ in children]
    offers = 0
    seek, resume, offer, miss = 0x4F2C, 0x4F74, 0x5338, 0x5414
    for step in range(540):
        side = step % 2
        frame = children[side]
        addr = word(frame + 4)
        label = (step // 2) % 90
        value = (step + 1) * 90 + label
        vm.x[4], vm.x[8] = frame, addr
        vm.x[13], vm.x[14], vm.x[15] = value, 0, 0
        vm.run(0x5160, 0x51A0)
        assert word(addr + 24) == label and word(addr + 28) == 0
        assert vm.run(0x51A0, (0x51D8, miss)) == 0x51D8
        assert word(frame + 4) == addr + 32
        bucket = buckets[side][label]
        link = bucket[-1] + 28 if bucket else heads[side] + 4 * label
        assert word(link) == addr
        bucket.append(addr)
        pc = resume
        for partner in buckets[1 - side][label]:
            assert vm.run(pc, (seek, offer)) == offer
            assert word(root + 28) == partner + 28
            assert tuple(vm.x[17:19]) == ((partner, addr) if side else (addr, partner))
            offers += 1
            vm.run(seek, seek + 24)
            pc = seek + 24
        assert vm.run(pc, (seek, offer)) == seek
        assert word(root + 28) == 0 and word(root + 24) == step + 1
    assert offers == 810
    cap.indexed(vm, 2)
    print("HT2 root, 90 labels, 540 appends, 810 ordered offers, duplicate and cap exits")


if __name__ == "__main__":
    check()
