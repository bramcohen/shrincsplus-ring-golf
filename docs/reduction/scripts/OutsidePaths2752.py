from pathlib import Path
import re,sys,hashlib
s=Path(sys.argv[1]).read_text()
def read(line):
 n,z=re.search(r'read 174 (\d+) (0x\w+)',line).groups()
 z=int(z,16)
 v=r=0
 for j in range(int(n)):
  t=z%4
  z>>=2
  if t==3:
   w=z%256
   z>>=8
   v=z%(1<<w)
   z>>=w
  elif t!=2:v=(1<<48) if t else 0
  r+=v<<(174*j)
 assert z==0
 return r
cache={}
known={}
for line in s.splitlines():
 if line.startswith('private def reusedWord'):cache[line.split()[2]]=read(line)
 if m:=re.match(r'  \| (\d+) => match b',line):p=int(m[1])
 if m:=re.match(r'    \| (\d+) => (.*)',line):
  k=(p,int(m[1]))
  assert k not in known
  known[k]=cache[m[2]] if m[2] in cache else read(line)
E=[((2*x-1)*2**(9-i),((2*x+1)*2**(9-i)+15)//16) for i in range(10) for x in range(2**i+1)]
R=[[e for e in E if e[0]<16*b+37 and b<e[1]] for b in range(62)]
assert max(map(len,R))<=64
def val(p,b):return 1 if b>=62 else tab.get((p,b),0)
tab={}
for a in reversed(range(62)):
 for b in set(z for _,z in R[a] if z<62):
  tab[a+1,b]=sum(val(b+1,z) for l,z in R[b] if l>=16*a+37)<<174
print(len(known),len(tab),max(map(len,R)),len(cache))
print(len(set(tab)^set(known)),sum(known.get(k,0)!=v for k,v in tab.items()))
assert all(known.get(k,0)==tab.get(k,0) for k in set(tab)|set(known))
print(hashlib.sha256(''.join(f'{p} {b} {v:x}\n' for (p,b),v in sorted(tab.items())).encode()).hexdigest())
