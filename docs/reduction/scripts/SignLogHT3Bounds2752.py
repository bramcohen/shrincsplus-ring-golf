"""Check the indexing and padding for the HT3 containment argument."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from Uniform2754WorkerThreeSignerSlots import Image

old = Image((HERE.parents[2] / 'src/SignImage2752.lean').read_text()).ops
pad = 0x1073
assert pad & 127 == 0x73 and pad not in (0x73, 0x100073)
local = (pad,)*4610 + old[4610:5255]
assert len(local) == 5255
for i, w in enumerate(old):
    pc = 4096 + 4*i
    if pc < 0x5808:
        assert local[i] == pad
    elif pc < 0x621c:
        assert local[i] == w
    else:
        assert i >= len(local)
print('HT3 region', len(local)-4610, 'legacy words,', len(old)-len(local), 'words above')
