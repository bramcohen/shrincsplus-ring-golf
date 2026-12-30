"""Print the isolated high-profile decoder test. No project imports."""
from pathlib import Path
from math import gcd
import sys

base = Path(__file__).resolve().parents[3]
source = (Path(sys.argv[1]) / 'Uniform2754PairedLowProfile17B9.lean').read_text()
data = source.split('def high : Table :=')[1]
line = next(t for t in data.splitlines() if t.startswith('  | 0,8,true => '))
a, p = (int(t, 0) for t in line.split('=> (')[1][:-1].split(','))
v = [(p >> (2*525*i)) % (1 << 525) for i in range(27)]
g = gcd(*v)
w = max(x//g for x in v).bit_length()
m = sum(1 << i for i, x in enumerate(v) if x)
z = sum((x//g) << (i*w) for i, x in enumerate(filter(bool, v)))
print((base / 'src/ShrinkProfile2752.lean').read_text())
print(f'theorem installed : ShrinkProfile2752.restore 525 27 {g} {w} {m} {hex(z)} = '
      f'({a},{hex(p)}) := by decide +kernel')
print('#print axioms installed')
