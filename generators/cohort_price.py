"""Reconcile the degree-resolved prefix with the ordinary ledger and its older bounds."""
import csv,math
from gap26_path import path
def suffix(w,t):return float(path(w[1],t)[0])
from pathlib import Path
from u34_gap_moment import C,rows
import deep_shapes as ds
def readcsv(name):
 with open(name+'.csv')as f:return list(csv.DictReader(f))
def key(r):return int(r['width']),int(r['q'])
def table(name):return {key(r):r for r in readcsv(name)}
prefix={(int(r[0]),int(r[1])):r for r in rows}
M={(*key(r),int(r['t'])):r for r in readcsv('u34_gap_moments')}
assert len(M)==44*84
G={(*key(r),int(r['t'])):float(r['gap_uG'])for r in readcsv('u34_gap_reprice')}
def moments(w,t):
 r=M[*w,t];a=[float(r[f'A{i}'])for i in range(29)]
 assert math.isclose(a[0],prefix[w][4+t],rel_tol=1e-10)
 assert all(v>=0 and (i<=w[1] or v==0)for i,v in enumerate(a))
 return a
def price(w,t,lo=11,hi=30):
 a=moments(w,t)
 coeff=(ds.profile(10,False,0,0),) if t==36 else C
 z=2*sum(n*a[k]/1024**i for i,c in enumerate(coeff)for k,n in enumerate(c)if lo<=k+i<=hi)
 if t<36 and lo==11 and hi==30:assert math.isclose(z,float(M[*w,t]['tail_uG']),rel_tol=1e-11)
 return z
def update(t,base):
 result=[]
 if t<=35:
  split={}
  for m in range(7,11):
   data=Path(f'u{t}split_{m}.txt').read_text().splitlines()
   split[m]={tuple(map(int,r[:2])):sum(map(float,r[2:]))for r in map(str.split,data)}
   assert len(data)==84 and split[m].keys()==prefix.keys()
 for w,r in sorted(base.items()):
  assert w in prefix
  new=price(w,t)*suffix(w,t)
  k='large' if t==36 else 'tail'
  old=float(r[k]);z=float(r['total'])-old+min(old,new)
  if t==34:z+=min(0,G[*w,t]*suffix(w,t)-float(r['gap']))
  if t<=35:
   for lo,hi,field in [(6,6,'m6'),(7,10,'m7to10')]:
    z+=min(0,price(w,t,lo,hi)*suffix(w,t)-float(r[field]))
   raw=sum(split[m][w]for m in split)
   assert raw<=float(r['m7to10'])+1e-6
   best=sum(min(price(w,t,m,m)*suffix(w,t),split[m][w]*suffix(w,40)) for m in split)
   z+=min(0,best-min(float(r['m7to10']),price(w,t,7,10)*suffix(w,t)))
  assert 0<=z<=float(r['total'])+1e-12
  result.append([*w,t,float(r['total']),min(old,new),z])
 return result
if __name__=='__main__':
 with open('cohort_cells.new','w')as f:
  out=csv.writer(f);out.writerow(['width','q','t','old','tail','total'])
  for t in (34,35,36):
   a=update(t,table('u%d_cells'%t))
   assert len(a)==84
   out.writerows(a)
   print(t,*[sum(v[j] for v in a)for j in (3,4,5)])
 Path('cohort_cells.new').replace('cohort_cells.csv')
 with open('cohort_screen.csv','w')as f:
  out=csv.writer(f);out.writerow(['t','tail','gap','both'])
  for t in range(34,26,-1):
   a=sum(price(w,t)for w in prefix);b=sum(G[*w,t]for w in prefix)
   print(t,a,b,a+b)
   out.writerow([t,a,b,a+b])
