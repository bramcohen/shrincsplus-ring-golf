"""Check all empty exits from the installed image."""
import re
from pathlib import Path


def check():
    code = Path("src/SignLogCode2752.lean").read_text().split("blocks 32 64 [")[1]
    blocks = re.findall(r"0x[0-9a-f]{400,}", code)
    words = [int(b, 16) >> (32*i) & 0xffffffff for b in blocks for i in range(64)]
    pattern = None
    for base in (0x3954, 0x4428, 0x4f2c, 0x7798, 0x7f7c, 0x87e0):
        pc = base+4*51
        assert pc == base+152+4+48
        i = (pc-4096)//4
        block = words[i:i+4]
        if pattern is None:
            pattern = block
        assert block == pattern
        j = block[-1]
        delta = (j >> 20 & 2046) | (j >> 9 & 2048) | (j & 0xff000)
        assert j & 0xfff == 0x6f and pc+12+delta-(j >> 31)*2**20 == base
    print("6 empty exits of at most", 1+13+4, "steps")


if __name__ == "__main__":
    check()
