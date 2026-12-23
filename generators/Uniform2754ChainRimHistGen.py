"""Generate an exact rank-catalogue witness from Alias29Alphabet.lean.
The executable check validates every rank in original multiplicity order.
"""
from pathlib import Path
import argparse
import re
from collections import Counter
from functools import lru_cache
import numpy as np

@lru_cache(maxsize=4)
def digits(b):
    key = 'top' if b==0 else 'second' if b==1 else 'middle' if b<8 else 'last'
    r = 255 if b<2 else 1445 if b<8 else 2025
    src = Path("Alias29Alphabet.lean").read_text()
    a = int(re.search(r"def "+key+r" : Nat := (0x[0-9A-Fa-f]+)",src)[1], 16)
    pos = np.array([[(a>>(16*j+4*i))%16 for i in range(4)] for j in range(r)])
    tree = np.zeros((16,)*4,dtype=np.int64)
    np.add.at(tree,tuple(pos.T),1)
    for i in range(4):
        tree = tree.cumsum(axis=i)
    f=[]
    for m in range(16):
        x = np.array([pos[:,i]-1 if (m>>i)&1 else np.full(r,15) for i in range(4)])
        f.append(tree[tuple(x)]*(x.min(axis=0)>=0))
    return f

def lanes(u,b,n,m):
    f = digits(b)
    start = 4 if b==0 else {16:3,32:2,64:1}[u] if b==1 else 0
    left = 0*f[0]
    for i in range(4):
        if not (m>>i)&1:
            left+=(8>>i)*f[m&((1<<i)-1)]
    def entrants(k):
        stop,carry=0*f[0],0*f[0]
        for i in range(k,4):
            if not (m>>i)&1:
                stop+=16*f[0]
            stop+=n*16*f[m&(1<<i)]
            for j in range(i+1,5):
                if (m>>j)&1:continue
                z=f[m&((1<<j)-(2<<i))]
                if j==4:carry+=(2<<i)*z
                else:stop+=((16>>j)<<i)*z
        return stop,carry
    return np.stack((left,f[m],*entrants(start),*entrants(max(start,2))),axis=1)

def histogram(u,b,n,m):
    lines = lanes(u,b,n,m)
    assert lines.min()>=0 and lines.sum(axis=1).max()<=620000
    tags={}
    index=[]
    for row in lines:
        code = sum(int(v)<<(20*j) for j,v in enumerate(row))
        index.append(tags.setdefault(code,len(tags)))
    bins = sum(v<<(11*i) for i,v in enumerate(index))
    hist = sum(v<<(11*i) for i,v in Counter(index).items())
    rows = sum(k<<(120*v) for k,v in tags.items())
    return bins,rows,len(tags),hist,len(index)

def emit(u,b,n,m):
    bins,rows,size,hist,r=histogram(u,b,n,m)
    print(f"namespace Slot{m}")
    print("set_option maxHeartbeats 14000000\nset_option maxRecDepth 16000")
    print(f"def bins := {bins:#x}\ndef rows := {rows:#x}")
    print(f"def mask : Masks.Mask := fun i => Nat.testBit {m} i.val")
    print(f"def f := fastRank {u} {b} {n} mask bins rows {size}")
    chunks=[]
    for lo in range(0,r,80):
        hi=min(r,lo+80)
        print(f"theorem slice{lo} : slice f {lo} {hi-lo} = true := by decide +kernel")
        chunks.append(f"(sliceValid slice{lo})")
    print(f"theorem catalog : checkRows {u} {b} {n} mask bins rows {size} = true := by")
    print("  apply Valid.done")
    print("  rw [←fastRankEq]")
    if chunks:
        result=chunks[0]
        for z in chunks[1:]:
            result=f"(Valid.next {result} {z})"
        print("  exact "+result)
    print(f"theorem counts : spectrum bins {r} = {hist:#x} := by decide +kernel")

    print(f"def bucket : Bucket := ⟨{size},bins,rows,{hist:#x}⟩")
    print(f"theorem ready : bucket.Good {u} {b} {n} {m} := ⟨catalog,counts⟩")
    print(f"end Slot{m}")

def emitAll(u,b,n,lo,step):
    ns=f'HistU{u}B{b}N{n}'
    if lo is None and step<16:
        for i in range(0,16,step): print(f"import Uniform2754ChainRim{ns}At{i}")
    else:
        print('import Uniform2754ChainRimBook')
        print('import Uniform2754ChainRimFlat')
    print('namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim')
    print('open Contacts')
    print(f'namespace {ns}')
    if lo is not None:
        for m in range(lo,min(16,lo+step)):emit(u,b,n,m)
        return
    if step==16:
        for m in range(16):emit(u,b,n,m)
    print('def catalogue : Catalogue := fun i => match i.val with')
    for m in range(15): print(f' | {m} => Slot{m}.bucket')
    print(' | _ => Slot15.bucket')
    print(f'theorem checked : Listed catalogue {u} {b} {n} := by')
    print('  intro i')
    print('  fin_cases i')
    for m in range(16):print(f'  · exact Slot{m}.ready')
    print(f'end {ns}')

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    for name in ('u','b','n'):parser.add_argument(name,type=int)
    parser.add_argument('--lo',type=int)
    parser.add_argument('--step',type=int,default=16)
    a=parser.parse_args()
    emitAll(a.u,a.b,a.n,a.lo,a.step)

