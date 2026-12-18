"""Direct 1531 alternative. Quantify simpler width-independent menus without altering input tables."""
import csv
from fractions import Fraction as F
from math import ceil
fees={}
for row in csv.DictReader(open('alias29_high_totals.csv')):
 if row['role']!='endpoint':fees[int(row['width']),int(row['q'])]=F(row['weight'])
raw={}
for name in ['pack_high_large','pack_high_dense','pack_join_early',*['pack_high_narrow'+str(q) for q in range(35,46)]]:
 phase = F(2049,2048) if name in ('pack_high_large','pack_high_dense') else 1
 for row in csv.DictReader(open(name+'.csv')):
  w,q,t,m=[int(row[k]) for k in ('width','q','t','m')]
  if (w,q) not in fees: continue
  key=w,q,t,m
  v=1+ceil(F(row['price'])*phase*fees[w,q]*1025*1024)
  raw.setdefault(key,{})[name]=v
assert len(raw)==30186
lo=sum(map(min,(p.values()for p in raw.values())))
assert lo==853474933,lo
def price(rule):
 return sum(p[rule(*k,p)] for k,p in raw.items())
def report(tag,v):
 print(tag,'delta',float((v-lo)/2**20),'total',1530.20125572+(v-lo)/2**20,flush=True)
large='pack_high_large'
dense='pack_high_dense'
def family(q):
 return 'pack_join_early' if q<=34 else 'pack_high_narrow'+str(q) if q<=45 else dense if 47<=q<=51 else large
report('no minimum',price(lambda w,q,t,m,p:family(q) if family(q) in p else large))
for t0 in (2,3,4,5,6,7,8,9):
 report('min depth '+str(t0),price(lambda w,q,t,m,p:large if q<=45 and t<t0 else min(p,key=p.get)))
for m0 in range(3,11):
 report('max markers '+str(m0),price(lambda w,q,t,m,p:large if q<=45 and m>m0 else min(p,key=p.get)))
for g in [(0,),(1,),(2,),(3,),(1,2),(1,3),(2,3),(0,1),(0,2),(0,3),(0,1,2),(1,2,3)]:
 by={}
 for k,p in raw.items():
  h=tuple(k[i] for i in g),tuple(p)
  a=by.setdefault(h,{n:0 for n in p})
  for n,v in p.items():a[n]+=v
 report('group '+str(g),sum(min(a.values())for a in by.values()))
for fields in [(0,1,2,3),(1,2,3),(1,2),(1,3),(2,3)]:
 by={}
 for k,p in raw.items():
  if k[1]>45 or len(p)==1: continue
  h=tuple(k[i] for i in fields)
  a=by.setdefault(h,[0,0])
  a[0]+=p[large]-min(p.values())
  a[1]+=1
 print('choices',fields,len(by),'total',sum(b for a,b in by.values()))
 for threshold in (1531,1535,1550,1600,1750):
  skip=count=drop=0
  for saved,b in sorted(by.values()):
   if 1530.20125572+(skip+saved)/2**20>threshold:break
   skip+=saved;drop+=b;count+=1
  print(threshold,'remaining groups',len(by)-count,'cells',sum(b for a,b in by.values())-drop,'penalty',skip/2**20)
