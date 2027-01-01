"""Verify the two orientations at each of six actual root sites."""
import re
from pathlib import Path


def check():
    code = Path("src/SignLogCode2752.lean").read_text().split("blocks 32 64 [")[1]
    blocks = re.findall(r"0x[0-9a-f]{400,}", code)
    words = [int(b, 16) >> (32*i) & 0xffffffff for b in blocks for i in range(64)]

    def word(pc):
        assert pc % 4 == 0
        return words[(pc-4096)//4]

    starts = [0x3a04, 0x44d8, 0x4fdc, 0x7848, 0x802c, 0x8890]
    bases = [0x3d20, 0x4834, 0x5338, 0x7b40, 0x8324, 0x8b88]
    for a, b in zip(starts, bases):
        assert word(a) == 0x71863  # bne x14, x0, +16
        for side in range(2):
            pc = a+4+12*side
            assert (word(pc), word(pc+4)) == [
                (0xa0893, 0xfe080913), (0xfe080893, 0xa0913)][side]
            jump = word(pc+8)
            assert jump & 0x800fffff == 0x6f
            edge = pc+8+((jump >> 20) & 0x7fe)
            assert word(edge) == 0x24620063 and edge+576 == b
            stops = {b, b+220} if a < 0x7000 else {0x8ce8, 0x136c}
            assert stops.isdisjoint([a, pc, pc+4, pc+8, edge])
    print("12 paths of five steps")


if __name__ == "__main__":
    check()
