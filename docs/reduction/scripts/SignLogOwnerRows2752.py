"""Check owner setup constants and list/head separation in the 2752 log image."""
from pathlib import Path
import re

SRC = Path(__file__).resolve().parents[3] / "src"


def image():
    source = SRC / "SignLogCode2752.lean"
    data = source.read_text().split("def code :")[1].split("]")[0]
    return [(int(w, 16) >> (32 * j)) & 0xffffffff
            for w in re.findall("0x[0-9a-fA-F]+", data) for j in range(64)]


def check():
    code = image()

    def word(pc):
        return code[(pc - 4096) // 4]

    def jump(pc, reg):
        jal = word(pc)
        assert jal & 4095 == (reg << 7) + 0x6f
        return (pc + (jal & 0xff000) + ((jal >> 20 & 1) << 11)
                + ((jal >> 21 & 1023) << 1) - ((jal >> 31) << 20))

    def loaded(pc, reg):
        a, b = word(pc), word(pc + 4)
        assert a & 4095 == (reg << 7) + 55
        assert b & 0xfffff == (reg << 15) + (reg << 7) + 19
        imm = (b >> 20) - (b >> 31) * 4096
        return (a & ~4095) + imm

    for start, seek, tail in ((0x74c0, 0x7798, [616]),
                              (0x7c28, 0x7f7c, [162, 274]),
                              (0x840c, 0x87e0, [162, 77, 211])):
        height = len(tail) + 3
        # Each row sets x15 with addi x15, x0, immediate.
        moduli = [word(pc) >> 20 for pc in range(start, seek, 4)
                  if word(pc) & 0xfffff == (15 << 7) + 19]
        assert moduli == [128, 512, 512] + [16] * (height - 4) + [256, 0]
        assert loaded(start + 12, 8) == 1150000
        for offset, cap in zip((204, 336, 468), (12250, 2640, 1250)):
            assert loaded(start + offset, 16) == 32 * cap
            assert loaded(start + offset + 8, 17) == 4 * cap
        assert jump(seek - 16, 1) == 0x3be8
        assert jump(seek + 152, 1) == 0x3c18
        assert jump(seek + 528, 1) == 0x3c54
        assert jump(seek + 600, 0) == seek + 1156
        assert [word(seek + i) for i in (576, 580, 584)] == [
            0x02040813, 0x01022223, 0xe00380e3]
        branch = word(seek + 584)
        offset = (((branch >> 8 & 15) << 1) + ((branch >> 25 & 63) << 5)
                  + ((branch >> 7 & 1) << 11) - ((branch >> 31) << 12))
        assert 584 + offset == 72
        cursor = 0x104000
        heads = []
        for level, cap in enumerate([0, 12250, 2640, 1250] + tail):
            for _ in range(1 << level):
                limit = cursor + 32 * cap
                if level == 1:
                    heads.append(limit)
                    assert limit + 512 <= cursor + 72 * cap
                cursor += 72 * cap
        assert cursor <= 0x800000
        assert heads[0] + 512 <= heads[1]
        for base in heads:
            assert base % 8 == 0
            for k in range(moduli[0]):
                addr = base + 4 * k
                assert addr & ~7 == base + 8 * (k // 2)
                assert addr + 4 <= base + 512
        print(f"height {height} heads {heads[0]:#x} {heads[1]:#x} end {cursor:#x}")


if __name__ == "__main__":
    check()
