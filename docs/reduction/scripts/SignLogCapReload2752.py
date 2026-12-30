"""Verify the shared root reload path on all six layouts."""
import re
from pathlib import Path


def check():
    code = Path("src/SignLogCode2752.lean").read_text().split("blocks 32 64 [")[1]
    blocks = re.findall(r"0x[0-9a-f]{400,}", code)
    words = [int(b, 16) >> (32*i) & 0xffffffff for b in blocks for i in range(64)]
    sites = (0x3954, 0x4428, 0x4f2c, 0x7798, 0x7f7c, 0x87e0)
    calls = (0x39ec, 0x44c0, 0x4fc4, 0x7830, 0x8014, 0x8878)
    trace = (0, *range(6, 15), *range(24, 33))
    assert len(trace) == 19
    for base, call in zip(sites, calls):
        assert base+4*38 == call
        for i in trace:
            assert words[(base-4096)//4+i] == words[(sites[0]-4096)//4+i]
    print("6 reloads of 19 steps")


if __name__ == "__main__":
    check()
