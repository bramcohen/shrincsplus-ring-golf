"""Candidate change confined to two weighted coordinates and the within-carry quotient."""
from fractions import Fraction as F
from math import factorial,ceil
from pathlib import Path
import sys,random,csv,io,contextlib
NUM=(745,820,828)
SLOTS=tuple(F(x,29)for x in NUM)
# start1, count1, start3, count3, weight class
boxes=((0,960,0,312,0),(960,32,0,312,1),(0,960,312,100,1),(960,32,312,100,2))
N=4992*2160
def position(a,b,f,nums=NUM):
 if not (0<=a<4992 and 0<=b<2160 and 0<=f<4002):raise ValueError()
 r=(f%29)*N+b*4992+a
 for x,w,y,h,i in boxes:
  if r<w*h*nums[i]:
   c,z=divmod(r,nums[i])
   return x+c%w,y+c//w,f//29,z
  r-=w*h*nums[i]
 raise AssertionError()
def invert(x,y,f,z,nums=NUM):
 if not 0<=f<138:raise ValueError()
 offset=0
 for a,w,b,h,i in boxes:
  if a<=x<a+w and b<=y<b+h:
   if not 0<=z<nums[i]:raise ValueError()
   r=offset+((y-b)*w+x-a)*nums[i]+z
   return r%4992,(r//4992)%2160,29*f+r//N
  offset+=w*h*nums[i]
 raise ValueError()
def test():
 assert sum(w*h*NUM[i]for x,w,y,h,i in boxes)==29*N<2**29
 assert 138*29==4002
 for x,w,y,h,i in boxes:
  for u in range(x,x+w):
   for v in range(y,y+h):
    for f,z in ((0,0),(137,NUM[i]-1)):
     assert position(*invert(u,v,f,z))==(u,v,f,z)
 rng=random.Random(29)
 for i in range(10000):
  a=rng.randrange(4992),rng.randrange(2160),rng.randrange(4002)
  assert invert(*position(*a))==a
 for u in (0,960):
  for v in (0,312):
   i=int(u>=960)+int(v>=312)
   for z in range(NUM[i]):
    out=u,v,83,z
    assert position(*invert(*out))==out
 print('Checked both endpoint fibers of 408704 weighted pairs, all inner aliases by class and 10000 random inputs.')
def masks(S=SLOTS):
 # Per failed leaf and per suffix after the first 512 positions.
 mx=max(S)
 rows=[960*S[i]+32*S[i+1] for i in range(2)]
 assert mx<=36 and max(rows)<=4992*6
 Z=2**18*N
 assert sum(w*h*S[i] for x,w,y,h,i in boxes)==N
 bad=mx*(614407+512*82)+max(rows)*512*2
 assert bad<=54300924
 print('Max single and per top leaf',mx,max(rows),'mask loss',float(bad),'legacy',54300924)
 print('Live fraction at least',float(1-bad/Z))
def exponent(L,s,Y):
 # Match the degree-89 majorant convention in J9Data92.
 x=((L-128)*s*2**80)//Y
 term=F(1);z=term
 for i in range(1,90):
  term*=F(x,i*2**80)
  z+=term
 return ceil(2**160/z)
def guard_screen():
 ns={'__file__':str(Path('game_guard.py').resolve())}
 with contextlib.redirect_stdout(io.StringIO()):
  exec(Path('game_guard.py').read_text().split("with (here/'game_endpoint.csv')")[0],ns)
 Z,M,acc,tiles,bits,guard,factor,top=[ns[k]for k in ('Z','Zm','a','tile','bits','guard_bound','factor','top')]
 out=[]
 for r,L,orig in ns['rows']:
  lo=hi=F(0)
  for i,(s,num) in enumerate(zip(SLOTS,(960*312,960*100+32*312,32*100))):
   e=[exponent(L,s,Y)for Y in (Z,M)]
   assert all(exponent(L,[25,30,36][i],Y)==orig[3*i+j][1]for j,Y in enumerate((Z,M)))
   sh=acc*num*2**18*s/M
   for n in range(1,101):
    def wt(bits):
     return max(ceil((L*s)**n*v/(factorial(n)*Y**n*2**(160-bits)))for Y,v in zip((Z,M),e))
    if n<=28:
     if n<=[28,26,14][i]:continue
     tilt=max(F(factorial(n),factorial(n-j)*8**j)for j in range(n+1))
     lo+=sh*F(wt(120),2**120)*tilt/2**[0,180,126][i]*F(top,255)*guard(n,14)
    else:hi+=sh*F(wt(160)*tiles(i,n),2**360)*factor(i,min(m for m in bits if m>=n))
  tail=acc*F((L*36)**101,factorial(101)*M**101)
  charge=(lo+hi+tail)*F(251,250)
  assert charge<F(223000,10**12)
  out.append([r,*[float(x*10**12)for x in (lo,hi,tail,charge,F(223000,10**12)-charge)]])
 with open('alias29_guard.csv','w')as f:
  w=csv.writer(f);w.writerow(['window','through28','29_100','tail101','charge','left']);w.writerows(out)
 print('Largest row',max(out,key=lambda r:r[-2]))
if __name__=='__main__':
 test();masks();guard_screen()
