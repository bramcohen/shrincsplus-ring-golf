"""Generate series modules and check all derived words. Pass source, output and orders."""
import re,sys
from pathlib import Path

def entries(t):
 return {(int(x),int(y)):int(z,16) for x,y,z in re.findall(r'\| (\d+), (\d+) => (0x[0-9a-f]+)',t)}

def advance(low,n,u,b,nextWord):
 s=4 if b==0 else ({16:3,32:2,64:1}[u] if b==1 else 0)
 shape=4-s if b<8 else 5
 r=[255]*4+[1445,2025]
 r=r[shape]
 p=[0,u,u,2*u-1,32*u-31][b] if b<5 else 1
 q=[u-1,u-1,u-1,2*(u-1),32*(u-1)][b] if b<5 else 1
 hits=16-2**s
 v=[(nextWord>>(256*i))%(1<<256) for i in range(n+1)]
 ans=[]
 for k in range(n+1):
  t=[]
  N=n-k
  for m in range(N+1):
   if k+m<=8:
    a=low[shape,k]>>(192*9*m)
    d=r*(16*r)**k*(32768*r)**m
   else:
    a=(15+2**192)**k*(24*(4-s)-hits+hits*2**192)**m
    d=16**k*32768**m
   c=sum(((a>>(192*i))%(1<<192))*v[i]*12321**(k+m-i)*10000**i for i in range(k+m+1))
   d*=10000**(k+m)
   t.append((c+d-1)//d)
  x=sum(vv<<(600*(N-i)) for i,vv in enumerate(t))
  B=1<<600
  req=[]
  for w in range(N+1):
   h=((1+4*B)**w*(q+p*B)**(N-w)*x>>(600*N))%B
   den=q**(N-w)*111**w
   req.append((h*100**w+den-1)//den)
  ans.append(max(req))
 return sum(vv<<(256*i) for i,vv in enumerate(ans))
import hashlib

src,out=map(Path,sys.argv[1:3])
out.mkdir(parents=True,exist_ok=True)
low=entries((src/'Uniform2754SmallBase.lean').read_text())
for n in map(int,sys.argv[3:]):
 old=f'Uniform2754SmallQ{n}'
 raw=(src/(old+'.lean')).read_bytes()
 table=entries(raw.decode())
 terminal=table[16,11]
 data={(16,11):terminal}
 defs=[f'private def t16_11 : Nat := {terminal:#x}']
 for b in reversed(range(11)):
  for u in ([16] if b>=5 else [16,32,64]):
   a=16 if b>=4 else u
   s=data[a,b+1]
   data[u,b]=advance(low,n,u,b,s)
   assert data[u,b]==table[u,b],(n,u,b)
   defs.append(f'private def t{u}_{b} : Nat := eval% deriveWord {n} {u} {b} t{a}_{b+1}')
 assert data==table
 text=re.sub(r'\| (\d+), (\d+) => 0x[0-9a-f]+',r'| \1, \2 => t\1_\2',raw.decode())
 text=text.replace('import Uniform2754SmallBase','import ShrinkSmallSeries2752').replace('def val :','\n'.join(defs)+'\ndef val :')
 text=text.replace('#print axioms verified',''.join(f'#print axioms pass{j}\n' for j in range(4))+'#print axioms verified')
 (out/f'Uniform2754SmallV{n}.lean').write_text(text)
 print(n,hashlib.sha256(raw).hexdigest(),hashlib.sha256(text.encode()).hexdigest(),len(raw),len(text.encode()))
 if n in (28,27):
  ns='Uniform2754.Small.Packed.Series'
  audit=f'import {old}\n'+text.split('def v :=')[0].replace(f'.Series.Q{n}',f'.Series.Trial{n}')
  audit+=f'''
theorem sameWord : val = {ns}.Q{n}.val := rfl
#print axioms sameWord
end {ns}.Trial{n}
'''
  (out/f'ShrinkSeriesAudit{n}2752.lean').write_text(audit)
