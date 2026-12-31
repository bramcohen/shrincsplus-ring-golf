"""Regenerate and check the two retained Lean numeral expressions from the repo root."""
from fractions import Fraction as F
from hashlib import sha256
from math import comb
from pathlib import Path
import re
import subprocess
import sys

BASE = 'd298a023a4c94b023c88aa57bf3b4678a413715a'
FILE = 'src/Uniform2752RetainedConcrete.lean'


def original(name):
    return subprocess.check_output(['git', 'show', f'{BASE}:{name}']).decode()


p = int(original('src/Alias29Pooled.lean').split('if k = 1 then [')[1].split(']')[0].split(',')[29])
z = 2**18*4992*2160 - (36*614407 + 512*36*82 + 512*4992*6*2)
acc = F(2**81*39*135*255**15*(2**62//255**6)*4002, 2**256)
w = 2**20*10**6*2**18*(960*100+32*312)*F(p, 2**200)*acc*2**127*F(820, 29*z)
spill = F(comb(29,19), 512**19) + F(10*comb(29,13), 2048**13) + F(11*comb(29,15), 1024**15)
old = original(FILE)
out = []
for name, size, before, after in [('early', 48, 4683366278015, 4683366279528),
                                   ('middle', 20, 136769858843, 136769859527)]:
    body = old.split(f'def {name} : List Item := [')[1].split(']')[0]
    rows = re.findall(r'⟨(\d+),(\d+),(true|false),(\d+)⟩', body)
    assert len(rows) == 9*size
    nums = [int(r[3]) for r in rows]
    packed = sum(((x+2**201-1) >> 201) << (36*i) for i,x in enumerate(nums))
    total = 0
    for i,(e,j,b,x) in enumerate(rows):
        r = i % size
        t = r+52 if size == 20 else 2*r if r < 4 else r+4
        assert (int(e), int(j), b == 'true') == ([1,2,3,4,5,8,13,20,33][i//size], t//2, t%2 == 1)
        y = (packed >> (36*i)) % 2**36 << 201
        assert int(x) <= y < int(x)+2**201
        total += y
    for v,low in [(sum(nums),before), (total,after)]:
        ticks = w*(F(v,2**345)+(spill if size == 48 else 0))
        assert low < ticks*100000 < low+1
    out.append(f'def {name} : List Item := readAmounts {size} {packed:#x}\n')
block = '\n'.join(out)
digest = sha256(block.encode()).hexdigest()
assert digest == 'fbe76378ff45d1e0776efe1ff87903ca3bf74991ee74184b143ad331f7b304ce'
if sys.argv[1:] == ['--emit']:
    print(block, end='')
else:
    assert block in Path(FILE).read_text()
    print(digest)
