"""Audit selection masks in the B2 families from ShrinkExcluded2752."""
from collections import Counter
from pathlib import Path
from hashlib import sha256
import csv
import re
import sys

root, table = map(Path, sys.argv[1:3])
with table.open() as fp:
    mods = {r['module']: r['sha256'] for r in csv.DictReader(fp, delimiter='\t')
            if r['family'] == 'B2'}
out = []
types = Counter()
for m in sorted(mods):
    q,b = map(int,re.fullmatch(r'Uniform2754PairedLowRun(\d+)B(\d+)',m).groups())
    data = (root/(m+'.lean')).read_bytes()
    assert sha256(data).hexdigest() == mods[m]
    text = data.decode()
    mask = 0
    rows = set()
    for x,y,z,val in re.findall(r'^  \| (\d+),(\d+),(\d+) => (0x\w+)',text,re.M):
        x,y,z = map(int,(x,y,z))
        v = int(val,16)
        assert max(x,y,z)<9 and (x,y,z) not in rows and v.bit_length() <= 208*18
        rows.add((x,y,z))
        for k in range(6):
            d = [(v >> (208*(3*k+f))) & ((1<<208)-1) for f in range(3)]
            assert all(d) or not any(d)
            if d[0]:
                mask |= 1 << (6*((9*x+y)*9+z)+k)
    assert text.count('=> 0x') == len(rows)
    assert '  | _,_,_ => 0\n' in text
    giant = int(re.search(r'def enormous := (0x\w+)',text)[1],16)
    assert giant.bit_length() <= 208*3*(q+1)
    types[re.search(r'def raw := (\w+)',text)[1]] += 1
    out.append(f'{q} {b} {mask.bit_count()} {mask:#x}\n')
payload = ''.join(out).encode()
assert len(out) == 198
print(len(out),types,sum(int(l.split()[2]) for l in out),len(payload),sha256(payload).hexdigest())
if len(sys.argv) == 4:
    with Path(sys.argv[3]).open('xb') as out_file:
        out_file.write(payload)
