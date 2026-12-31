from pathlib import Path
import re
S=2**64
W=2**32
z=18446798701602677395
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
def points(C,A,z):
 G=[]
 x=up(z,z)
 for i in range(2,2*C+1):
  j=i//2
  G.append(((i-j)*j,up(up(x,A[i-j]),A[j])))
  x=up(x,z)
 return G
def owner(k):
 u=S
 for bit in (1,0,0,0):
  u=up(u,u)
  if bit:u=up(u,z)
 half,cap={4:(25,616),5:(17,274),6:(15,211)}[k]
 A=[S]*6
 for C,n in [(5,half),(half,cap)]:
  G=points(C,A,u); A=[S]
  for t in range(1,n+1):
   A.append(max(A[-1],next((g for p,g in G if p>=t),G[-1][1])))
 return A
def gen(C,A,b,N,seed):
 G=points(C,A,z)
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
sizes=[0,0,0]
for k in (4,5,6):
 name=f'Uniform2754V{k}.lean'
 s=subprocess.check_output(['git','show',revision+':src/'+name],cwd=root).decode()
 old+=len(s.encode())
 t='import SearchProposal2752\n'+s
 pattern=r'def (\w+) : List Nat := eval% ShrinkCostDiff2752.read (\d+) (0x[0-9a-f]+)'
 decls={m[1]:m for m in re.finditer(pattern,s)}
 def replace(name,expr):
  global t
  t=t.replace(decls[name][0],f'def {name} : List Nat := eval% SearchProposal2752.{expr}')
 A=owner(k)
 assert A==read(int(decls['owners'][2]),int(decls['owners'][3],16))
 sizes[0]+=len(A)
 replace('owners',f'owners {dict(zip([4,5,6],[25,17,15]))[k]} {len(A)-1}')
 arg='owners'
 for i,b,C in re.findall(r'theorem lev(\d) : lev 18446798701602677395 (\d+) (\d+)',s):
  namev='v'+i
  m=decls[namev]
  v=read(int(m[2]),int(m[3],16))
  b=int(b)
  assert b in (4,8,9)
  seed=[]
  code='[]'
  if b==4:
   word=prefix(int(m[3],16))
   seed=read(80,word)
   code=f'(ShrinkCostDiff2752.read 80 {hex(word)})'
  assert gen(int(C),A,b,len(v),seed)==v
  sizes[1]+=len(v)
  sizes[2]+=len(seed)
  replace(namev,f'level {b} {C} {len(v)} {arg} {code}')
  arg=f'(full 200 {namev})'
  A=full(v)
 assert t.count('eval% SearchProposal2752.')==len(decls)==k
 assert re.findall('^theorem .*$',s,re.M)==re.findall('^theorem .*$',t,re.M)
 outputs[name]=t.encode()
assert sizes==[1104,8030,240]
h=sha256()
for name,data in sorted(outputs.items()):
 h.update(name.encode()+b'\0'+data+b'\0')
print(*sizes,old,sum(map(len,outputs.values())),h.hexdigest())
if len(sys.argv)==2:
 d=Path(sys.argv[1])
 d.mkdir()
 for name,data in outputs.items():
  (d/name).write_bytes(data)
