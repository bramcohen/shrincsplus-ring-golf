"""Rebuild histogram modules. Supply private source, output and suffixes."""
from pathlib import Path
import hashlib
import re
import sys


def validate(bins, rows, freq, m, size):
    assert m<=2025 and size<=m
    seen={}
    x=y=z=0
    for i in range(m):
        j=(bins>>(11*i))%2048
        w=(rows>>(120*j))%(1<<120)
        if w not in seen:
            y+=w<<(120*len(seen))
            seen[w]=len(seen)
        assert seen[w]==j
        x+=j<<(11*i)
        z+=1<<(11*j)
    assert (len(seen),x,y,z)==(size,bins,rows,freq)


src,out=map(Path,sys.argv[1:3])
out.mkdir(parents=True,exist_ok=True)
for k in sys.argv[3:]:
    old='Uniform2754ChainRimHist'+k
    raw=(src/(old+'.lean')).read_bytes()
    key=k.split('At')[0]
    ns=raw.decode().splitlines()[2].split()[1]
    tests=[]
    def change(match):
        slot,t=match.groups()
        b,r=[int(x,0) for x in re.findall(r'def (?:bins|rows) := (0x\w+)',t)]
        u,v,n,size=map(int,re.search(r'def f := fastRank (\d+) (\d+) (\d+) mask bins rows (\d+)',t).groups())
        m,f=re.search(r'theorem counts : spectrum bins (\d+) = (0x\w+)',t).groups()
        assert f'⟨{size},bins,rows,{f}⟩' in t and f'Nat.testBit {slot} i.val' in t
        validate(b,r,int(f,0),int(m),size)
        data=f'def xyz := eval% buildHistogram {u} {v} {n} {slot} {m}\ndef bins := xyz.1\ndef rows := xyz.2.1'
        t=re.sub(r'def bins := .*\ndef rows := .*',data,t)
        t=t.replace(' = '+f+' :=',' = xyz.2.2 :=').replace(','+f+'⟩',',xyz.2.2⟩')
        assert '0x' not in t
        names=re.findall(r'^theorem (\w+)',t,re.M)
        t+=''.join('#print axioms '+x+'\n' for x in names)
        tests.append(f'theorem eq{slot} : Slot{slot}.bucket = _root_.{ns}.Hist{key}.Slot{slot}.bucket := rfl\n#print axioms eq{slot}\n')
        return 'namespace Slot'+slot+'\n'+t+'end Slot'+slot
    text=re.sub(r'namespace Slot(\d+)\n(.*?)end Slot\1\b',change,raw.decode(),flags=re.S)
    assert len(tests)>0 and len(tests)==text.count('def bucket')
    text=text.replace('import Uniform2754ChainRimFlat','import ShrinkHist2752')
    if 'theorem checked' in text:
        text=text.replace('end Hist'+key,'#print axioms checked\nend Hist'+key)
    total=text.count('#print axioms')
    (out/('Uniform2754ChainRimBins'+k+'.lean')).write_text(text)
    print(k,hashlib.sha256(raw).hexdigest(),hashlib.sha256(text.encode()).hexdigest(),len(raw),len(text.encode()),len(tests),total)
    if k in ('U64B1N2At8','U16B8N1At14'):
        trial=text.replace('namespace Hist'+key,'namespace Trial'+key)
        audit=f'import {old}\n'+trial+''.join(tests)
        (out/('ShrinkHistAudit'+k+'2752.lean')).write_text(audit)
