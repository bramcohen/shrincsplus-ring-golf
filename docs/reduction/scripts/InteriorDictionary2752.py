"""Generate two transport suppliers. Pass an optional new output directory."""
from hashlib import sha256
from pathlib import Path
import json
import re
import sys

root=Path(__file__).resolve().parents[3]/'src'
prefix='Uniform2752InteriorBandTransportCheck'
defs="""def digit (w x i : Nat) : Nat := (x >>> (w*i)) % (2^w)
def expand (b n w dict len ids : Nat) : List (List Nat) :=
  (List.range len).map fun i =>
    let row := dict >>> (b*n*digit w ids i)
    (List.range n).map fun j => digit b row j

theorem expand_length (b n w dict len ids : Nat) :
    (expand b n w dict len ids).length = len := by
  simp only [expand, List.length_map, List.length_range]

"""
if len(sys.argv)==2:
    dest=Path(sys.argv[1])
    dest.mkdir()
for suffix,c,b,n,w in [('', 'N',6,16,7),('G','G',8,32,9)]:
    f=root/(prefix+suffix+'.lean')
    s=f.read_text()
    chunks=re.findall(r'^def (W'+c+r'\d+) : List \(List Nat\) := (.*)$',s,re.M)
    assert len(chunks)==(9 if c=='N' else 25)
    table={}
    body=[]
    for i,(name,data) in enumerate(chunks):
        rows=json.loads(data)
        assert name==f'W{c}{i}' and len(rows)==(1 if i+1==len(chunks) else 64)
        assert all(len(row)==n and all(0<=x<2**b for x in row) for row in rows)
        ids=sum(table.setdefault(tuple(row),len(table))<<(w*j) for j,row in enumerate(rows))
        body.append((name,data,rows,ids))
    assert len(table)<=2**w
    bank=sum(x<<(b*(n*r+j)) for row,r in table.items() for j,x in enumerate(row))
    t=s
    for name,data,rows,ids in body:
        for i,row in enumerate(rows):
            r=(ids>>(w*i))%(2**w)
            assert row==[(bank>>(b*(n*r+j)))%(2**b) for j in range(n)]
        t=t.replace(':= '+data+'\n',f':= expand {b} {n} {w} bank{c} {len(rows)} {hex(ids)}\n',1)
        t=t.replace(f'{name}.length = {len(rows)} from rfl',f'{name}.length = {len(rows)} from by rw [{name}, expand_length]')
    k=t.index(f'def W{c}0')
    t=t[:k]+(defs if c=='N' else '')+f'def bank{c} : Nat := {hex(bank)}\n\n'+t[k:]
    reports=''.join('#print axioms '+nm+'\n' for nm in re.findall(r'^theorem (\w+)',t,re.M))
    t=t.replace('\nend '+f.stem,'\n'+reports+'end '+f.stem)
    assert t.count(', expand_length]')==len(chunks)
    assert t.count('decide +kernel')==s.count('decide +kernel')
    assert t.count('#print axioms ')==t.count('theorem ')
    print(c,len(table),len(s.encode()),len(t.encode()),sha256(t.encode()).hexdigest())
    if len(sys.argv)==2:
        (dest/f.name).write_text(t)
