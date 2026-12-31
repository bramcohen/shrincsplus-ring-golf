"""Locate both scalar parent names in the archived schedule set."""
from hashlib import sha256
from pathlib import Path
import re
import sys

folder = Path(sys.argv[1])
plans = sorted(p for p in folder.glob('*.*.tsv') if re.fullmatch(r'[A-Z][A-Za-z]*\.\d+\.tsv', p.name))
digest = sha256()
pairs = []
children = {f'ProductScalar{k}_{width}Cuts2752' for k,width in
            zip((8,11,13,16,18,21,23,26,9,12,14,17,19,22,24,27), (16,16,32,16,32,16,32,16,32,16,32,16,32,16,32,16))}
for path in plans:
    data = path.read_bytes()
    digest.update(path.name.encode() + b'\0' + sha256(data).digest())
    rows = [s.split('\t') for s in data.decode().splitlines()]
    assert len(rows) == int(path.name.split('.')[1])
    assert len({r[0] for r in rows}) == len(rows)
    pair = []
    for letter in 'CE':
        name = 'Uniform2752FinalPProductScalarCells' + letter
        hit, = [r for r in rows for module in r[-1].split() if module == name]
        pair.append(hit[0])
    omitted = children - {m for r in rows for m in r[-1].split()}
    assert not omitted or omitted == {'ProductScalar8_16Cuts2752','ProductScalar9_32Cuts2752'}
    pairs.append((path.stem,*pair,len(children)-len(omitted)))
print('schedules',len(pairs),'joint',sum(c==e for _,c,e,_ in pairs),'digest',digest.hexdigest())
assert digest.hexdigest() == '4cc9396346f278832821ac50bf2da788c80e8cd904ff661323c2af41f1ab59e6'
print('| Schedule | C | E | Cut names |')
print('|---|---|---|---:|')
for plan,c,e,count in pairs:
    print(f'| {plan} | {c} | {e} | {count} |')
