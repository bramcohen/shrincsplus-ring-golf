"""Check the additional retry words against the packer layout."""
from pathlib import Path
import re

source = (Path(__file__).resolve().parents[3] / "src/SignHeadCells.lean").read_text()
cells = source.split("def pads : List Word :=", 1)[1].split("]", 1)[0]
head = [int(x, 16) for x in re.findall(r"0x[0-9a-f]+", cells)]
base = 0x70000
assert head == [base + 16] + [
    base + 24*i + j for i in range(134, 139) for j in (8, 16)
] + [base + 24*i + 16 for i in range(139, 144)]
path = [base + 24*i + 16 for i in range(144, 180)]
root = list(range(5008, 5040, 8))
assert len(set(head + path + root)) == 56
for x in head + path + root:
    assert 5008 <= x < 5040 or x == 0x70010 or 0x70c98 <= x < 0x710e0
    for lo, hi in [(4096, 4192), (0x58000, 0x5f700), (0x70000, 0x70010),
                   (0x70678, 0x70c90), (0x710e0, 0xff6000)]:
        assert x + 8 <= lo or hi <= x
print("16 head pads, 36 path pads, 4 quotient words")
