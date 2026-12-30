"""Encode cost vectors. Supply source directory, output directory, table indices."""
import ast
import hashlib
from pathlib import Path
import re
import sys


def pack(values):
    x=y=2**64
    diffs=[]
    for v in values:
        d=v+y-2*x
        diffs.append(2*d if d>=0 else -2*d-1)
        x,y=v,x
    z=bits=0
    for k in range(0,len(diffs),8):
        group=diffs[k:k+8]
        w=max(group).bit_length()
        assert w<128
        z|=w<<bits
        bits+=7
        for e in group:
            z|=e<<bits
            bits+=w
    s=z
    x=y=2**64
    for k,v in enumerate(values):
        if k%8==0:
            w=s%128
            s>>=7
        e=s%(1<<w)
        s>>=w
        a=(2*x+e//2 if e%2==0 else max(0,2*x-(e//2+1)))
        assert a>=y
        x,y=a-y,x
        assert x==v
    assert s==0
    return z


src,out=map(Path,sys.argv[1:3])
out.mkdir(parents=True,exist_ok=True)
for i in sys.argv[3:]:
    uniform=i.startswith('U')
    old=('Uniform2754' if uniform else 'Alias29Cost')+i
    prefix='Uniform2754.' if uniform else 'Alias29.SearchCost.'
    target='Uniform2754V'+i[1:] if uniform else 'Alias29Diff'+i
    raw=(src/(old+'.lean')).read_bytes()
    names=[]
    def replace(m):
        v=ast.literal_eval(m[2])
        names.append((m[1],len(v)))
        return f'def {m[1]} : List Nat := eval% ShrinkCostDiff2752.read {len(v)} {pack(v):#x}'
    pattern=r'^def (owners|v\d+) : List Nat := (.*)' if uniform else r'^def (v\d+) : List Nat := (.*)'
    body='import ShrinkCostDiff2752\n'+re.sub(pattern,replace,raw.decode(),flags=re.M)
    thms=re.findall(r'^theorem (\w+)',body,re.M)
    assert len(names)>0 and len(thms)>=len(names)
    body=re.sub(r'^#print axioms .*\n','',body,flags=re.M)
    body=body.replace('end '+prefix, ''.join('#print axioms '+n+'\n' for n in thms)+'end '+prefix)
    assert body.count('#print axioms')==len(thms)
    (out/(target+'.lean')).write_text(body)
    print(i,hashlib.sha256(raw).hexdigest(),hashlib.sha256(body.encode()).hexdigest(),len(raw),len(body.encode()),sum(s for _,s in names),len(thms))
    if uniform or i in ('3','7'):
        ns=prefix+(i if uniform else 'T'+i)
        new=prefix+'Pilot'+i
        audit='import '+old+'\n'+body.replace(ns,new)
        if uniform:
            audit=re.sub(r'^(?:theorem |#print |def J ).*\n','',audit,flags=re.M)
        left=','.join(new+'.'+n for n,_ in names)
        right=','.join(ns+'.'+n for n,_ in names)
        audit+=f'''
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000
theorem sameCostVectors{i} : [{left}] = [{right}] := rfl
#print axioms sameCostVectors{i}
'''
        (out/('ShrinkCostAudit'+i+'2752.lean')).write_text(audit)
