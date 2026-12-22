from functools import cache
from deep_shapes import total,cap
P=2049
def feasible(n,r,q,u,t,c):
 B=0;parts=[]
 for i in range(1,min(11,45-t)+1):
  j=1<<i
  h=min(n,j,(j*(n+q)+(P-1)*r)//P)
  B=B*2+q*h;parts.append(h)
  if n*j>B+u[t+i]*h:return False
  if i==11:
   # Pay terminal coverage at most h per site, less any mandatory overlap.
   e=u[t+i];v=min(2,e)*h;e=max(0,e-2)
   for k,g in enumerate(parts):
    if q*g>=h:break
    z=min(e,e);e-=z;v+=z*(h-q*g)
   if n*j>B+v:return False
 return True
@cache
def sweep(q):
 u={45:2*q};d={45:3*q}; c={(45,1<<j):cap(q,45,1<<j)for j in range(12)}
 for t in range(44,0,-1):
  u[t]=d[t]=0
  for n in range(min(P,total(q,t),d[t+1]),0,-1):
   if d[t]>=n+q:break
   if not feasible(n,min(n+q,P-n),q,u,t,c):continue
   u[t]=max(u[t],n)
   l,h=-1,min(n+q,P-n)
   while h>l+1:
    r=(h+l)//2
    if feasible(n,r,q,u,t,c):h=r
    else:l=r
   d[t]=max(d[t],n+q-h)
  c[t,2048]=u[t]
  for j in range(10,-1,-1):
   w=1<<j
   c[t,w]=min(cap(q,t,w),u[t],(q+c[t+1,2*w])//2)
 return u,d

from pathlib import Path
def pay(q,t,n,r,u):
    b=0
    for i in range(1,min(11,45-t)+1):
        j=1<<i
        m=min(n,j,(j*(n+q)+2048*r)//2049)
        if i==1:g=m
        b=2*b+q*m
        e=u[t+i]
        credit=min(2,e)*m+max(0,e-2)*max(0,m-(q*g if i==11 else 0))
        yield (b+credit)//j,i

def certify(q,t,u,d):
    top=min(2049,total(q,t),d[t+1])
    for reject,high,cut in [(False,top,u[t]),(True,u[t],d[t]-q)]:
        while high>cut:
            def bounds(a):
                r=min(high+q,2049-a)
                if reject:r=min(r,high+q-d[t]-1)
                return min(pay(q,t,high,r,u))
            low=cut+1
            while True:
                price,h=bounds(low)
                if price<low:break
                low=price+1
                if low>high:raise ValueError(q,t,high,cut,reject)
            yield reject,low,high,h
            high=low-1

def emit(lo,hi):
 import re
 caps={int(q):int(z)for q,z in re.findall(r'^def cap(\d+) : ℕ := (\d+)',Path('Alias29WaveNumbers.lean').read_text(),re.M)}
 name='Uniform2754HighSourceOrbitFirstLoad'+str(lo)
 rows=['import Uniform2754HighSourceOrbitFirstScreen','import Alias29WaveNumbers',
       'namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave.Cyclic',
       'set_option maxHeartbeats 30000000','set_option maxRecDepth 30000']
 def word(a):
  assert all(0<=x<4096 for x in a.values())
  return sum(x<<16*(46-t)for t,x in a.items())
 for q in range(lo,hi+1):
  u,d=sweep(q)
  U=word({**u,46:q});D=word(d)
  z=caps[q]
  out=[]
  for t in range(1,45):
   assert total(q,t)==((z>>16*(46-t))%4096)
   a=[];b=[]
   for reject,l,h,j in certify(q,t,u,d):
    (b if reject else a).append(16*l+j)
   out.append('('+str(a)+','+str(b)+')')
  rows.extend([f'def firstU{q} : ℕ := {U}',f'def firstD{q} : ℕ := {D}',
               f'def firstRows{q} : List (List ℕ × List ℕ) := [',',\n'.join(out)+']',
               f'theorem firstBook{q} : Book {q} cap{q} firstU{q} firstD{q} :=',
               f'  witnessed (xs:=firstRows{q}) (by decide +kernel)',f'#print axioms firstBook{q}'])
 rows.append('end Short2755.Primary.RootGame.Alias29.Contacts.Wave.Cyclic')
 Path(name+'.lean').write_text('\n'.join(rows)+'\n')


emit(29,29)
for start in range(30,74,11):emit(start,start+10)
