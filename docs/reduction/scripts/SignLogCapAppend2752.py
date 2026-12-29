"""Check append calls and the shared helper return address."""
import re
from pathlib import Path


def check():
    code = Path("src/SignLogCode2752.lean").read_text().split("blocks 32 64 [")[1]
    blocks = re.findall(r"0x[0-9a-f]{400,}", code)
    words = [int(b, 16) >> (32*i) & 0xffffffff for b in blocks for i in range(64)]
    for pc in (0x3b88, 0x469c, 0x51a0, 0x79a8, 0x818c, 0x89f0):
        j = words[(pc-4096)//4]
        delta = (j >> 20 & 2046) | (j >> 9 & 2048) | (j & 0xff000)
        assert j & 0xfff == 0xef and pc+delta-(j >> 31)*2**20 == 0x3c54
        assert words[(pc-4096)//4+12] == 0x02040813
    assert words[(0x3ca4-4096)//4] == 0x02c08067
    print("6 indexed append calls")


if __name__ == "__main__":
    check()
