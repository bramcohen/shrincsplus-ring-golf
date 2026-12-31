"""Reproduce and check the multiplicity stream for each of five alphabets."""
import hashlib
import itertools
from collections import Counter
from pathlib import Path
import re

import subprocess

src=subprocess.check_output(['git','show','027fe2d8420f1a2b85bbc220dced730450510188:src/Alias29Alphabet.lean'])
assert hashlib.sha256(src).hexdigest()=='f1a2b8ce9e867180e673a47bc49b8dc0ac0d4672a1a42916e69656b69da71210'
specs=[('top',7,8),('second',6,9),('middle',8,12),('last',7,12),('guard',11,22)]
data=re.findall(r'def (\w+) : Nat := (0x\w+)\ntheorem \w+ : ∀ i < (\d+)',src.decode())
result=[]
for (name,c,s),(key,word,n) in zip(specs,data,strict=True):
    assert name==key
    if name=='guard':
        rows=[i+16*j+256*(22-i-j) for i in range(12) for j in range(14) if i+j<=22]
    else:
        rows=[i+16*j+256*k+4096*(s-i-j-k) for i,j,k in itertools.product(range(c+1),repeat=3)
              if 0<=s-i-j-k<=c]
    v=int(word,16)
    counts=Counter((v>>(16*i))%65536 for i in range(int(n)))
    assert len(set(rows))==len(rows) and set(counts)<=set(rows)
    assert max(counts.values())<8
    packed=sum(counts[x]<<(3*i) for i,x in enumerate(rows))
    out=[x for i,x in enumerate(rows) for _ in range((packed>>(3*i))%8)]
    assert len(out)==int(n) and v==sum(x<<(16*i) for i,x in enumerate(out))
    result.append(f'{name} {hex(packed)}')
payload = ('\n'.join(result)+'\n').encode()
assert hashlib.sha256(payload).hexdigest() == 'cac70a1b1692d2eca280e72b973a797daf40d59c75ea8bea314bc121bbf10e29'
packed_source = Path('src/AlphabetRuns2752.lean').read_text()
for line in result:
    name,value=line.split()
    assert f'def {name} : Nat := (eval% packWords (expand ' in packed_source
    decl=next(row for row in packed_source.splitlines() if row.startswith(f'def {name} : '))
    assert decl.endswith(f' {value}))')
print('verified five ordered streams',hashlib.sha256(payload).hexdigest())
