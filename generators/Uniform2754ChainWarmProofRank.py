"""Reconstruct the exact ordered catalogue columns and emit Lean kernel checks."""
from pathlib import Path
from functools import cache
import math,re
D=Path(__file__).parent
UNIT=1<<500

@cache
def hist(u,b,s,x):
    path=D/f'Uniform2754ChainRimHistU{u}B{b}N{s}At{x//2*2}.lean'
    if not path.exists():
        path=D/f'Uniform2754ChainRimHistU{u}B{b}N{s}At{x//8*8}.lean'
    if not path.exists():
        path=D/f'Uniform2754ChainRimHistU{u}B{b}N{s}.lean'
    f=path.read_text().split(f'namespace Slot{x}\n')[1].split(f'end Slot{x}')[0]
    rows=int(re.search('def rows := (0x[0-9a-fA-F]+)',f)[1],16)
    size,freq=re.search('def bucket : Bucket := ⟨(\\d+),bins,rows,(0x[0-9a-fA-F]+)⟩',f).groups()
    freq=int(freq,16)
    return [(freq>>(11*i)&2047,[(rows>>(120*i+20*j))%2**20 for j in range(6)])for i in range(int(size))]

@cache
def moments(u,b,s,x,q):
    h=560*(q+1)
    return sum(f*(a+(c<<560)+((d+(e<<560))<<h)+((g+(j<<560))<<(h*(q+1))))**q for f,(a,c,d,e,g,j) in hist(u,b,s,x))

def value(u,b,q,l,t,x,j,z):
    idx=560*(j+(q+1)*(l+(q+1)*t))
    def cost(s):
        return sum((-1)**((x^y).bit_count())*((moments(u,b,s,y,q)>>idx)%2**560)for y in range(16) if x&y==x)
    R=255 if b<2 else 1445 if b<8 else 2025
    den=(16*R)**q*4096**(l+t)*math.comb(q,t)*math.comb(q-t,l)*R
    if b==8:v=cost(1)
    elif z:v=cost(2)-cost(0);den*=2
    else:v=cost(0)
    v=max(0,v)
    return (v*UNIT+den-1)//den

def emit():
    out=['''import Uniform2754ChainRimBooks
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Contacts
set_option maxHeartbeats 10000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 40000
noncomputable section

def rankPair (u : ℕ) (b : Fin 11) (q l t : ℕ) (m : Fin 16) (j : ℕ) (tag : Bool) :=
  splitPrice (shelf u b 0) (shelf u b 2) (decide (t=0)) b.val (2^500) q l t j m tag
def rankFinal (q l t : ℕ) (m : Fin 16) (j : ℕ) :=
  finalCost HistU16B8N1.catalogue 8 (2^500) q l t j m
def testColumn (q l t : ℕ) (m : Fin 16) := (List.range (q+1)).flatMap fun j =>
  [rankPair 16 7 q l t m j false,rankPair 16 7 q l t m j true,rankFinal q l t m j]
def rootColumn (q l t : ℕ) := (List.range (q+1)).flatMap fun j =>
  [rankPair 16 0 q l t 0 j false, rankPair 16 0 q l t 0 j true,
   rankPair 16 1 q l t 0 j false, rankPair 16 1 q l t 0 j true,
   rankPair 32 1 q l t 0 j false, rankPair 32 1 q l t 0 j true,
   rankPair 64 1 q l t 0 j false, rankPair 64 1 q l t 0 j true]
''' ]
    for q in range(4):
        for l in range(q+1):
            for t in range(q-l+1):
                name=f'{q}{l}{t}'
                args=f'{q} {l} {t}'
                rows=[]
                for m in range(16):
                    v=[value(16,b,q,l,t,m,j,z)for j in range(q+1)for b,z in [(7,0),(7,1),(8,0)]]
                    rows.append('['+', '.join(hex(i) for i in v)+']')
                out.append(f'def reference{name} : List (List ℕ) := [\n  '+',\n  '.join(rows)+']')
                out.append(f'theorem exactColumns{name} : (List.finRange 16).map (testColumn {args}) = reference{name} := by decide +kernel')
                roots=[value(u,b,q,l,t,0,j,z)for j in range(q+1)for u,b in [(16,0),(16,1),(32,1),(64,1)]for z in range(2)]
                out.append(f'def roots{name} : List ℕ := ['+', '.join(hex(i)for i in roots)+']')
                out.append(f'theorem exactRoots{name} : rootColumn {args} = roots{name} := by decide +kernel')
    out.append('#print axioms exactColumns311')
    out.append('#print axioms exactRoots311')
    (D/'Uniform2754ChainWarmProofRank.lean').write_text('\n'.join(out)+'\n')
if __name__=='__main__':emit()
