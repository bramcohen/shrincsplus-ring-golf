from pathlib import Path
import re
S=2**64
W=2**32
def read(n,B):
 x=y=S
 a=[]
 for i in range(n):
  if i%8==0:w=B%128;B>>=7
  e=B%(1<<w);B>>=w
  v=max(0,2*x+(-(e+1)//2 if e%2 else e//2)-y)
  a.append(v)
  x,y=v,x
 return a
def full(A):
 y=[S];T=1
 for v in A:
  y+=[v]*(T-len(y)+1)
  T+=max(1,T//200)
 return y
def up(a,b):
 return a*b//S+1
def points(C,A,z,B):
 G=[]
 x=up(z,z)
 for i in range(2,2*C+1):
  j=i//2
  G.append(((i-j)*j,up(up(x,A[i-j]),B[j])))
  x=up(x,z)
 return G
def gen(C,A,B,b,N,seed):
 G=points(C,A,z,B)
 c=1<<b
 H=[];i=2
 while i<=2*C:
  H.append(G[i-2]);i+=1+i//48
 T=1;v=S;ans=[];l=h=0
 for i in range(N):
  X=(T-1)*c
  thr=X+X//8+16*c+{4:2026,3:901,2:401}.get(b,0)
  while h<len(H) and H[h][0]<=thr:h+=1
  pc=H[h][0] if h<len(H) else S
  if T>80:
   while l<len(G) and G[l][0]<=X:l+=1
  if i<len(seed):v=seed[i]
  else:
   q=W;acc=0
   for data,idx,lim in ((G,l,pc),(H,h,S)):
    for r in range(idx,len(data)):
     p,g=data[r]
     if p>=lim:break
     if p<=X:continue
     u=p*(c-1)
     t=u*W//(u+(p-X)**2)+1
     if t<q:acc+=g*(q-t);q=t
   acc+=q*G[-1][1]
   v=max(v,(acc+W-1)//W)
  ans.append(v)
  T+=max(1,T//200)
 return ans

from hashlib import sha256
import subprocess,sys

root=Path(__file__).resolve().parents[1]
revision='e5218de4e6e82e71d16cc62501eff15100042dc3'
def prefix(B):
 # Ten complete eight-entry blocks, including their seven-bit widths.
 pos=0
 for _ in range(10):
  pos+=7+8*((B>>pos)%128)
 return B%2**pos

outputs={}
old=0
total=seeds=levels=0
for k in range(8):
 name=f'Alias29Diff{k}.lean'
 s=subprocess.check_output(['git','show',revision+':src/'+name],cwd=root).decode()
 old+=len(s.encode())
 t='import SearchDiffProposal2752\n'+s
 pattern=r'def (\w+) : List Nat := eval% ShrinkCostDiff2752.read (\d+) (0x[0-9a-f]+)'
 decls={m[1]:m for m in re.finditer(pattern,s)}
 tables={'tips':[S]*int(re.search(r'List.replicate (\d+) S',s)[1])}
 for m in re.finditer(r'theorem lev\d+ : lev (\d+) (\d+) (\d+) (tips|\(full 200 v\d+\)) (tips|\(full 200 v\d+\)) (v\d+) = true',s):
  z,b,C=map(int,m.groups()[:3])
  l,r,v=m.groups()[3:]
  a=decls[v]
  n,word=int(a[2]),int(a[3],16)
  row=read(n,word)
  cnt=80 if b in (2,3,4) else 0
  code=f'(ShrinkCostDiff2752.read 80 {hex(prefix(word))})' if cnt else '[]'
  seed=read(cnt,prefix(word)) if cnt else []
  val=gen(C,tables[l],tables[r],b,n,seed)
  assert val==row
  t=t.replace(a[0],f'def {v} : List Nat := eval% SearchDiffProposal2752.level {z} {b} {C} {n} {l} {r} {code}')
  tables[f'(full 200 {v})']=full(row)
  total+=n;seeds+=cnt;levels+=1
 assert len(tables)-1==len(decls)
 assert re.findall("^theorem .*$",s,re.M)==re.findall("^theorem .*$",t,re.M)
 outputs[name]=t.encode()
assert (total,seeds,levels)==(34945,1600,75)
h=sha256()
for name,data in sorted(outputs.items()):
 h.update(name.encode()+b'\0'+data+b'\0')
print(total,seeds,levels,old,sum(map(len,outputs.values())),h.hexdigest())
if len(sys.argv)==2:
 d=Path(sys.argv[1])
 d.mkdir()
 for name,data in outputs.items():
  (d/name).write_bytes(data)
