"""Check the normalized top walk instruction slice."""
from pathlib import Path
import re


def check():
    src = Path(__file__).resolve().parents[3] / "src"
    packed = (src / "SignLogCode2752.lean").read_text().split("blocks 32 64 [", 1)[1].split("]", 1)[0]
    words = [(int(block, 16) >> (32*i)) & 0xFFFFFFFF
             for block in re.findall(r"0x[\da-fA-F]+", packed) for i in range(64)]
    data = (src / "SignHT3Select.lean").read_text().split("def code :", 1)[1].split("]", 1)[0]
    walk = [int(word, 16) for word in re.findall(r"0x[\da-fA-F]+", data)]
    lo, hi = 0x151C, 0x1C88
    assert (lo - 0x1000) // 4 == 327 and hi - lo == 475 * 4
    assert all(not lo <= stop < hi for stop in (0x1D68, 0x142C, 0x136C))
    band = words[327:327+475]
    assert len(band) == 475 and len(walk) == 80 and band[-80:] == walk
    assert hi - 4 + 0x3094 == 0x4D18 and walk[-1] == 0x094030EF
    print("HT3 walk and final HT2 call checked on the 475-word slice")


if __name__ == "__main__":
    check()
