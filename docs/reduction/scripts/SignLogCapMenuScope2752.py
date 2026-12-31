"""Check the installed owner menu calls and the ranges used by all three flag loads."""
from pathlib import Path
import runpy


def check(src):
    read = runpy.run_path(str(src.parent / 'docs/reduction/scripts/SignLogBootTop2752.py'))['code']
    code = read((src / 'SignLogCode2752.lean').read_text())

    def word(pc):
        return code[(pc - 4096) // 4]

    def jump(pc, w):
        return pc + (w & 0xff000) + ((w >> 20 & 1) << 11) + ((w >> 21 & 1023) << 1) - (w >> 31 << 20)

    def load(w):
        return w >> 12 & 7, w >> 15 & 31, w >> 20, w >> 7 & 31

    program = range(4096, 4096 + 4*len(code), 4)
    assert not any(word(p) & 127 == 111 and jump(p, word(p)) == 0x6da8 for p in program)
    literals = [p for p in program if word(p) >> 20 == 0xda8 and word(p) & 127 == 19]
    assert literals == [0x78b0, 0x8094, 0x88f8]
    for p in literals:
        # LWU x14,40(x4), LUI, ADDI and JALR into the common menu.
        assert [word(p + i) for i in (-8, -4, 0, 4)] == [
            0x02826703, 0x000077b7, 0xda878793, 0x000780e7]
    flags = [p for p in range(0x6da8, 0x7164, 4) if word(p) & 127 == 3 and word(p) >> 20 == 56]
    assert flags == [0x6e28, 0x6e78, 0x6ee0]
    assert [load(word(p)) for p in flags] == [(3, 31, 56, 6), (3, 22, 56, 7), (3, 22, 56, 7)]
    for depth in (4, 5, 6):
        count = 2**depth
        cleared = {0x80000 + 64*j + 56 for j in range(128*count)}
        used = set()
        for frame in range(count, 2*count):
            base = 0x80000 + 8192*(frame - count)
            for side in range(2):
                used.update(base + 64*(20 + 25*side + k) + 56 for k in range(25))
                used.update(base + 64*(5*(2*side + e) + n) + 56 for e in range(2) for n in range(5))
        assert len(used) == 70*count and used <= cleared
        print(depth, len(used), len(cleared))


if __name__ == '__main__':
    check(Path(__file__).resolve().parents[3] / 'src')
