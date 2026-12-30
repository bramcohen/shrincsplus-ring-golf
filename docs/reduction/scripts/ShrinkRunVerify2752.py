"""Independently read back mask bits, tests and proof endpoints in a chain tree."""
import re
import sys
from pathlib import Path
from collections import defaultdict

root,tree = map(Path,sys.argv[1:3])
parts = defaultdict(list)
counts = [0,0,0,0]
for f in tree.glob('*.lean'):
    new = f.read_text()
    oldname = f.name.replace('MaskRun','Run').replace('Closed2752','')
    parent = re.search(r'Run(\d+)B(\d+)\.lean$',oldname)
    old = ((root if parent else Path('src'))/oldname).read_text()
    canonical = new.replace('MaskRun','Run').replace('ClosedProfile','Profile')
    for p in (r'^def (?:source|raw|result|schedule) := .*',r'^theorem (?:at\d+|replay\d+|part\d+|digits|broadOK|bounded|below) : .*'):
        assert re.findall(p,old,re.M)==re.findall(p,canonical,re.M),oldname
    for dep in re.findall(r'^import (\w+)',new,re.M):
        if 'MaskRun' in dep:
            assert (tree/(dep+'.lean')).exists()
        elif 'Profile' in dep:
            assert dep.endswith('Closed2752')
        else:
            assert 'PairedLowRun' not in dep
    for lo,n in re.findall(r'test raw offers (\d+) (\d+) = true',new):
        key = re.search(r'Run(\d+B\d+)',oldname)[1]
        parts[key].extend(range(int(lo),int(lo)+int(n)))
        assert f'fitsSlice mask raw {lo} {n}' in new
    counts[3] += len(re.findall(r'^theorem at\d+ ',new,re.M))
    if not parent:
        continue
    mask = int(new.split('def mask : Nat := ')[1].split()[0],16)
    for line in old.splitlines():
        if ' => 0x' not in line:
            continue
        key,value = line.split(' => ')
        x,y,z = map(int,key.split('|')[1].strip().split(','))
        word = int(value,16)
        counts[0] += 1
        for k in range(6):
            marked = bool(mask & (1 << (486*x+54*y+6*z+k)))
            for _ in range(3):
                word,d = divmod(word,16**52)
                assert bool(d)==marked
            if marked:
                counts[1] += 1
                mask -= 1 << (486*x+54*y+6*z+k)
        assert word == 0
    assert mask==0
    counts[2] += 1
assert len(parts)==counts[2] and all(sorted(xs)==list(range(9)) for xs in parts.values())
assert counts[3]*3==counts[2]
print('columns, picks, parents, openings',counts)
