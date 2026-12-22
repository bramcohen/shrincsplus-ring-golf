"""Keep original thresholds in lexicographic order for kernel-side checks."""
from packing import record,fold,hx
from pathlib import Path
import numpy as np
import sys,re
def locations(s,N):
 name=('top','second','second','second','middle','last')[s]
 data=Path('Alias29Alphabet.lean').read_text()
 word=int(re.search('def '+name+r' : Nat := 0x([0-9a-fA-F]+)',data)[1],16)
 a=np.array([[(word>>(4*i+16*j))&15 for i in range(4)]for j in range(N)])
 L=int(a.max())+2
 z=np.zeros((L-1,)*4,dtype=np.int64)
 np.add.at(z,tuple(a.T),1)
 for i in range(4):z=z.cumsum(axis=i)
 for i in range(4):z=-np.diff(z,axis=i,prepend=0,append=0)
 return L,z.reshape(-1)
def gen(fn):
 f=open(fn)
 for line in f:
    h,N,mask,n=map(int,line.split())
    if h>40:break
    if h%8 or mask:
        for _ in range(n):next(f)
        continue
    s=h//8;L,z=locations(s,N)
    positions=iter(np.flatnonzero(z))
    records=[0]*L**4
    for _ in range(n):
        p=list(map(int,next(f).split()));w=sum(p[9:])//2048
        if w:
            i=next(positions)
            assert z[i]==w
            records[i]=record(p[0]+p[1],p[2],p[3]+p[4],p[5],w)
    assert next(positions,None) is None
    out=['import Uniform2754SmallDense',f'namespace Uniform2754.Small.Packed.Dense.S{s}',
       'set_option maxRecDepth 24000','def data : ℕ → ℕ → ℕ']
    for j in range(L*L):
        m=fold(records[j*L**2:(j+1)*L**2],96)
        if m:out.append(f'  | {j//L}, {j%L} => {hx(m)}')
    out+=['  | _, _ => 0',f'end Uniform2754.Small.Packed.Dense.S{s}']
    Path(f'Uniform2754SmallPlane{s}.lean').write_text('\n'.join(out)+'\n')
if __name__=='__main__':gen(sys.argv[1])
