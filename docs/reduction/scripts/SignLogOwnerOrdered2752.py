"""Check capped owner entry, decoder windows and return displacement."""
from pathlib import Path
import re


def words(src):
    out = []
    for count, block in re.findall(r"blocks 32 (\d+) \[([^\]]+)\]", src):
        for value in re.findall(r"0x[0-9a-fA-F]+", block):
            out.extend((int(value, 16) >> (32 * j)) & 0xffffffff
                       for j in range(int(count)))
    return out


def check():
    src = Path(__file__).resolve().parents[3] / "src"
    old, new = (words((src / name).read_text())
                for name in ("SignImage2752.lean", "SignLogCode2752.lean"))
    assert (len(old), len(new)) == (7964, 8006)
    total = 0
    for start, end in [(0x151c, 0x1564), (0x20b0, 0x2648)]:
        a, b = (start - 4096) // 4, (end - 4096) // 4
        assert old[a:b] == new[a:b]
        total += b - a
    assert new[(0x2130 - 4096) // 4] == 0x73
    for base in (0x7b40, 0x8324, 0x8b88):
        a = (base - 4096) // 4
        changed = [(i, old[a+i], new[a+i]) for i in range(58)
                   if old[a+i] != new[a+i]]
        assert changed == [(35, 0x04048a63, 0x04048863)]
    assert 3147 + 20 * 435 + 353 == 12200
    assert 40 + 12200 + 13 + 1 + 3 == 12257
    assert 35 + 80 // 4 == 55
    assert 35 + 84 // 4 == 56
    print(total, "identical decoder and packet words, 3 patched returns")


if __name__ == "__main__":
    check()
