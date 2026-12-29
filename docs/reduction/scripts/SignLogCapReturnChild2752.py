"""Check every accepted first-pass child return."""
import re
from pathlib import Path


def check():
    code = Path("src/SignLogCode2752.lean").read_text().split("blocks 32 64 [")[1]
    blocks = re.findall(r"0x[0-9a-f]{400,}", code)
    words = [int(b, 16) >> (32*i) & 0xffffffff for b in blocks for i in range(64)]
    seeks = (0x3954, 0x4428, 0x4f2c, 0x7798, 0x7f7c, 0x87e0)
    calls = (0x3b88, 0x469c, 0x51a0, 0x79a8, 0x818c, 0x89f0)
    for seek, call in zip(seeks, calls):
        i = (call-4096)//4+12
        add, store, branch = words[i:i+3]
        assert (add, store) == (0x02040813, 0x01022223)
        assert branch & 0x1fff07f == 0x38063
        offset = ((branch >> 7) & 30) | ((branch >> 20) & 2016)
        offset += ((branch >> 7) & 1)*2048-(branch >> 31)*4096
        assert call+56+offset == seek+72
    print("6 child returns at seek word 18")


if __name__ == "__main__":
    check()
