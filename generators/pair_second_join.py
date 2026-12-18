"""Join the first complete cover with a four-window delayed suffix.
Usage: python3 -B pair_second_join.py wings_fast 16,20,24,28 [output.csv]
Tier numbers apply to q values strictly above the preceding tier. Missing files skip rows.
"""
import numpy as np, csv, sys, tempfile, subprocess
from pathlib import Path
from functools import cache
from collections import Counter,defaultdict
from unified_small import prefix,g
from jointcover import shapes
@cache
def generators(m):
 c=Counter()
 for z in shapes(m):
  js=[11-((b-a).bit_length()-1)for a,b in z]
  c[(js[0],*sorted(js[1:-1]),js[-1])]+=1
 return c
def coefficients(f):
 for m in range(3,11):
  for lag in range(4):
   z=np.zeros((9,m+1,m+1,m+1))
   @cache
   def first(gen):
    if not gen:return np.ones((1,1,1))
    i=len(gen)-1;j=gen[-1]
    latest=9+int(i>0);u=j+int(i==m-1)
    a=first(gen[:-1])
    b=np.zeros((i+2,)*3)
    b[:-1,:-1,:-1]=a
    for start,dest in ((lag+4,b[1:,:-1,:-1]),(lag+8,b[:-1,1:,:-1]),(lag+12,b[:-1,:-1,1:])):
     dest+=a*2.**(-min(11,max(latest,start)-u))
    return b
   for js,n in generators(m).items():
    z[min(js)]+=first(js)*(n<<max(0,js[-1]-1))
   for minimum in range(6):
    a=z[minimum:].sum(0)
    for i,j,l in zip(*np.nonzero(a)):print(lag,minimum,m,i,j,l,a[i,j,l],file=f)
   first.cache_clear()
def run(name,tiers,out):
 files={};seen=set();totals=Counter()
 for tier in tiers:
  for b in range(4,33,4):
   p=Path(f'{name}{tier}_{b}.bin')
   if p.exists() and p.stat().st_size:files[tier,b]=(p,[])
 for src in ('multi_deep_top','pair_second_prefix','offblock_fixed_prefix','offblock_fixed_mprefix','wings_aligned'):
  for line in open(src+'.txt'):
   v=line.split();aligned=src.startswith('offblock')or src=='wings_aligned'
   if aligned:v.insert(4,'0')
   t,w,q,k,e,m=map(int,v[:6]);k+=int(aligned)
   assert not e and len(v[6:])==q+2-k-m
   tier=next((u for u in tiers if u>=q),None)
   if (tier,t+(-t)%4)not in files:continue
   key=t,w,q,k,m
   assert key not in seen
   seen.add(key)
   files[tier,t+(-t)%4][1].append((key,line.split()[5 if aligned else 6:]))
 assert files
 with tempfile.TemporaryDirectory()as d:
  tmp=Path(d)
  with (tmp/'c').open('w')as f:coefficients(f)
  subprocess.run(['clang++','-O3','-std=c++17','pair_second_join.cpp','-o',str(tmp/'x')],check=True)
  with (tmp/'in').open('w')as f:
   for path,rows in files.values():
    print(path,len(rows),file=f)
    for (t,w,q,k,m),data in rows:
     print(t,w,q,k,m,max(0,11-(w.bit_length()-1)-t),g(w,t),*data,file=f)
  with (tmp/'in').open()as f:
   child=subprocess.Popen([str(tmp/'x'),str(tmp/'c')],stdin=f,stdout=subprocess.PIPE,text=True)
   for path,rows in files.values():
    for (t,w,q,k,m),data in rows:totals[t,w,q,m]+=float(next(child.stdout))
   assert child.wait()==0
 with open(out,'w')as f:
  a=csv.writer(f);a.writerow(['t','width','q','m','price'])
  for t in range(2,32):
   for w,q in sorted(prefix):
    tier=next((u for u in tiers if u>=q),None)
    if (tier,t+(-t)%4)not in files:continue
    for m in range(3,11):
     if q>=m:
      for k in range(int(t%4==0),q+2-m):assert (t,w,q,k,m) in seen,(t,w,q,k,m)
     a.writerow([t,w,q,m,totals[t,w,q,m]])
   print(t,sum(totals[t,w,q,m]for w,q in prefix for m in range(3,11)))
 print('sum',sum(totals.values()),'tables',len(files))
if __name__=='__main__':run(sys.argv[1],sorted(map(int,sys.argv[2].split(','))),sys.argv[3]if len(sys.argv)>3 else 'pair_second_merged.csv')
