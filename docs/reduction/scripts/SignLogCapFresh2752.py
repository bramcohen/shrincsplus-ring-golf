"""Check first scan offsets and sibling selection."""
import re
from pathlib import Path


def check():
    code = Path("src/SignLogCode2752.lean").read_text().split("blocks 32 64 [")[1]
    blocks = re.findall(r"0x[0-9a-f]{400,}", code)
    words = [int(b, 16) >> (32*i) & 0xffffffff for b in blocks for i in range(64)]
    for base in (0x3954, 0x4428, 0x4f2c, 0x7798, 0x7f7c, 0x87e0):
        for i in range(18, 33):
            assert words[(base-4096)//4+i] == words[(0x3954-4096)//4+i]
    for root in (0x92040, 0x101040):
        for side in (0, 1):
            child = root+64+64*side
            assert child ^ 64 == root+64+64*(1-side)
    print("6 return paths of 15 steps")


if __name__ == "__main__":
    check()
