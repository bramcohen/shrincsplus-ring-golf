from pathlib import Path
import re,sys
def dec(m):
 n,z=int(m[1]),int(m[2],16)
 v=w=0
 for j in range(n):
  t=z%4
  z>>=2
  if t==3:v=z%(2**49);z>>=49
  elif t!=2:v=2**48 if t else 0
  w+=v<<(49*j)
 assert z==0
 return hex(w)
S=2**48
def test(name,n,step,hi,factor,den,levels):
 s=Path(sys.argv[1],'Uniform2754OutsideStored'+name+'.lean').read_text()
 s=re.sub(r'\(eval% ShrinkFieldTags2752.read 49 (\d+) (0x\w+)\)',dec,s)
 vals=[int(v,0) for v in re.findall(r'^  \| \d+ => (\w+)',s,re.M)]
 assert len(vals)==levels*n
 E=[((2*x-1)*2**(9-i),((2*x+1)*2**(9-i)+step-1)//step,15 if hi==7 and i==6 else 1) for i in range(hi) for x in range(2**i+1)]
 R=[[e for e in E if e[0]<step*b+37 and b<e[1]] for b in range(n)]
 def eligible(b,p):return [(z,w) for l,z,w in R[b] if not p or l>=step*(p-1)+37]
 def get(m,b,p):return S if b>=n else vals[m*n+b]>>(49*p)&(2*S-1)
 def calc(m,b,p):return min(S,max(get(m-1,b+4,p) if m else 0,(factor*sum(w*get(m,z,b+1) for z,w in eligible(b,p))+den-1)//den))
 marked={(0,0)}
 for b in range(n):
  for p in range(b+1):
   if (b,p) in marked:marked.update((t,b+1) for t,w in eligible(b,p) if t<n)
 count=0
 for m in range(levels):
  for b in range(n):
   row=0
   for p in range(n+int(name=='DepleteTable')):
    if name=='DepleteTable' and (b,p) not in marked:v=S
    elif p>b:v=0 if name=='ExceptionTable' else S
    else:v=calc(m,b,p)
    row+=v<<(49*p)
    count+=1
   assert row==vals[m*n+b]
  if name=='DepleteTable':assert 64*get(0,0,0)<=S
  if name=='ExceptionTable' and m>=2:assert 64*get(m,0,0)<=m*S
  if name=='FutureTable':assert 3700*get(0,0,0)<=S
 print(name,count,[get(m,0,0) for m in range(levels)])
test('DepleteTable',40,12,10,30,2048,1)
test('ExceptionTable',40,12,10,30,2048,5)
test('FutureTable',62,16,7,28,2047,1)
