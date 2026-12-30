"""Repack the exact compact-store leaves. Check each decoded word against the source."""
from pathlib import Path
from hashlib import sha256
import re
import sys

root,dest=map(Path,sys.argv[1:3])
dest.mkdir()
widths=((8,12,15,21),(6,10,13,21),(0,3,7,13))
class Bits:
    def __init__(self):
        self.z=self.n=0
    def put(self,w,v):
        assert 0<=v<1<<w
        self.z |= v<<self.n
        self.n+=w
    def pop(self,w):
        self.z,r=divmod(self.z,1<<w)
        self.n-=w
        assert self.n>=0
        return r

def encode_tags(word,bits):
    prev=[0,0,0]
    for _ in range(512):
        word,t=divmod(word,1<<53)
        bits.put(1,int(t!=0))
        if t:
            assert t>>52==1
            a=[t%2**20,t>>20&0xfffff,t>>40&4095]
            for i,v in enumerate(a):
                if i==1:
                    bits.put(1,int(any(a[1:])))
                    if not any(a[1:]):break
                d=v-prev[i]
                code=2*d if d>=0 else -2*d-1
                j=next(j for j,w in enumerate(widths[i]) if code<1<<w)
                bits.put(2,j)
                bits.put(widths[i][j],code)
                prev[i]=v
    assert not word

def decode_tags(bits):
    def field(p,i):
        v=bits.pop(widths[i][bits.pop(2)])
        return p-(v+1)//2 if v%2 else p+v//2
    out=x=y=k=0
    for j in range(512):
        if not bits.pop(1):continue
        x=field(x,0)
        t=2**52+x
        if bits.pop(1):
            y=field(y,1)
            k=field(k,2)
            t+=y*2**20+k*2**40
        out+=t<<(53*j)
    return out

def encode_protos(word,bits):
    for _ in range(64):
        word,row=divmod(word,1<<1029)
        a=[(row>>(21*j))%2**21 for j in range(49)]
        assert a[0] in (0,2**20)
        bits.put(1,a[0]>>20)
        for j in range(0,48,6):
            diffs=[a[i]-a[i+1] for i in range(j,j+6)]
            w=max(diffs).bit_length()
            bits.put(5,w)
            for d in diffs:bits.put(w,d)
    assert not word

def decode_protos(bits):
    out=0
    for j in range(64):
        x=bits.pop(1)<<20
        row=x
        for i in range(48):
            if i%6==0:w=bits.pop(5)
            x-=bits.pop(w)
            assert x>=0
            row+=x<<(21*(i+1))
        out+=row<<(1029*j)
    return out

def replace(m):
    word=int(m[0],16)
    bits=Bits()
    (encode_tags if kind=='tags' else encode_protos)(word,bits)
    z=bits.z
    assert (decode_tags if kind=='tags' else decode_protos)(bits)==word
    assert bits.n==0 and bits.z==0
    counts[kind]+=1
    candidate=f'(eval% ShrinkStoreWords2752.{kind} {z:#x})'
    return min((m[0],candidate),key=len)

manifest=[]
counts=dict(tags=0,protos=0)
total=0
for d in map(int,sys.argv[3:] or (3,9)):
    base='Uniform2754ChainCompactStore'+(str(d) if d else 'Root')
    source=(root/(base+'.lean')).read_text()
    s='import Mathlib.Tactic.Eval\nimport ShrinkStoreWords2752\n'+source
    s=s.replace('set_option maxHeartbeats 7000000','set_option maxHeartbeats 200000000')
    for kind in ('tags','protos'):
        line=next(l for l in s.splitlines() if l.startswith('def '+kind+' '))
        assert ('(i%512)' if kind=='tags' else '(i%64)') in line
        s=s.replace(line,re.sub(r'0x[0-9a-f]+',replace,line))
    if d:
        s=s.replace(f'Dataset.B{d}',f'Dataset.WordsB{d}')
        m=base+'Words2752'
    else:
        m='Uniform2754ChainCompactStoreSeed'
        test=s.replace('Dataset.B0','Dataset.Trial0').replace(' B0.', ' Trial0.').replace('def root ', 'def trialRoot ')
        test='import '+base+'\n'+test+'''
namespace Uniform2754.ChainCompact.Page.Dataset
set_option maxRecDepth 32000
set_option maxHeartbeats 40000000
theorem sameRootTags : Trial0.tags = B0.tags := rfl
theorem sameRootProtos : Trial0.protos = B0.protos := rfl
theorem sameRootStore : trialRoot = root := rfl
#print axioms sameRootTags
#print axioms sameRootProtos
#print axioms sameRootStore
end Uniform2754.ChainCompact.Page.Dataset
'''
        (dest/'ShrinkRootStoreAudit2752.lean').write_text(test)
    old=len(source.encode())
    new=len(s.encode())
    total+=old-new
    print(d,old,new,old-new)
    (dest/(m+'.lean')).write_text(s)
    manifest.append(f'{sha256(s.encode()).hexdigest()} {m}\n')
print(total,counts,sha256(''.join(sorted(manifest)).encode()).hexdigest())
