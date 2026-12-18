"""Conditional estimate of the hybrid sorted-count and ordered fractional repair.
old is the archive control. 2fracold, 4fracold use merged depths. 4frac uses
the interior-lag correction. q<=34 uses the partial prefix, 35..45 narrow.
These are model diagnostics. The costs are invalid as physical bounds without
a joint assignment and a checked rolling transfer. Run in this folder.
"""
import csv, subprocess, math, struct, sys, os
from collections import defaultdict, Counter
from pathlib import Path
from functools import cache
from deep_shapes import cap
from pair_second_join import coefficients
ns={}
exec(Path('pair_second_partial_join.py').read_text().split('def builder')[0],ns)
grant=ns['grant']
out=Path(sys.argv[1]);out.mkdir(exist_ok=True)
q=int(sys.argv[2])
modes=sys.argv[3:] or ['old','2fracold','4fracold','4frac']

one={(0,0,0):1.}
def mul(A,B):
 out=Counter()
 for (j,l,e),v in A.items():
  for (x,y,z),w in B.items():out[j+x,l+y,e+z]+=v*w
 return out
def add(A,B):
 out=Counter(A);out.update(B);return out
def scale(A,k):return {j:v*k for j,v in A.items()}
def price(A,p):return sum(v*p**l*.011**max(0,e-l)*.017**min(j-l,j-e) for (j,l,e),v in A.items())
@cache
def orderedSlot(t,i,J,G,R,quarter,mode,p):
 if G<=0:return one
 start=2 if quarter else 1
 d=512>>J
 def single(j):
  e=int(i+j+1<=4 or 'force' in mode)
  r=2.**(j-9+(1 if t==36 else 0 if t==35 else -1))
  return {(1,0,e):1+2**(j+1-start),(1,1,e):r*(3 if t>=35 or 'old' in mode else 4)}
 rows=[((512>>j)-d,single(j))for j in range(start,J)]
 @cache
 def rec(j,g,L):
  if g<=0:return one
  if j>=len(rows) or q*rows[j][0]<g:return {}
  P=one
  H=Counter()
  @cache
  def fractional(g,R):
   if g<=0 or not R:return one
   A=Counter()
   for w,a in rows[j:]:A.update(scale(mul(a,fractional(g-w,R-1)),min(1.,w/g)))
   return A
  if 'frac' in mode:
   P=min(P,fractional(g,2),fractional(g,3),key=lambda P:price(P,p))
  for w,a in rows[j:]:H.update(scale(a,min(1.,w/g)))
  if price(H,p)<price(P,p):P=H
  if not L:return P
  w,A=rows[j];B=one;C=Counter()
  for m in range(min(L,(g+w-1)//w)+1):
   D=rec(j,g-m*w,0) if m==L else rec(j+1,g-m*w,L-m)
   C.update(mul(B,D))
   B=scale(mul(B,A),1/(m+1))
  return min((P,C),key=lambda P:price(P,p))
 Q=rec(0,G,R)
 if Q==one:return one
 return add(Q,{(1,0,1):1.5 if quarter else 1.,(1,1,1):3/512 if quarter else 1/(256 if t==36 else 512)})
@cache
def slot(t,a,mode,var,p):
 i=(t-1)%4+1
 J=8 if t<=34 else 7
 d=512>>J; depth=int(mode[0])
 G=512-((cap(q,t+11,1024)+1)//2 if t<=34 else cap(q,45,512) if t==35 else 0)-q*d-max(0,(1<<i)-d)*a
 A=orderedSlot(t,i,J,G,depth,False,mode,p)
 if not var or i==4 or A==one or 'skip' in mode:return A
 H=256-cap(q,t+10,256)-4*q-(4*a if i==3 else 0)
 Q=orderedSlot(t,i,7,H,depth,True,mode,p)
 if Q==one:return A
 F={(1,0,1):1.,(1,1,1):1/512}
 return add(add(A,scale(F,-1)),mul(F,Q))
for stem in ('pack_join','pack_transfer'):
 if stem=='pack_transfer' and os.getenv('DROP_DISCOUNT'):
  path=out/'full.cpp'
  path.write_text(Path('pack_transfer.cpp').read_text().replace('pow(1./3,s)','1.'))
  subprocess.run(['clang++','-std=c++17','-O3',path,'-o',out/'full'],check=True)
  continue
 if not (out/stem).exists():
  subprocess.run(['clang++','-std=c++17','-O3',stem+'.cpp','-o',out/stem],check=True)
if not (out/'coeff').exists():
 with (out/'coeff').open('w') as f:coefficients(f)
def source(q):
 partial=q<=34
 original=Path(f'pack_high_partial_{q}.txt' if partial else f'alias29_high_tmp/raw/p{q}.txt')
 if q<=45 and original.exists():return original
 z=out/f'p{q}.txt'
 if not z.exists():
  root=out/('partial' if partial else 'raw')
  if not (root/'top').exists():
   subprocess.run([sys.executable,'-B','pack_high_partial.py' if partial else 'pack_high_prep.py',root],check=True)
   if not partial:
    subprocess.run(['clang++','-std=c++17','-O3','pack_high_top.cpp','-o',root/'top'],check=True)
  limit=10 if partial else 6 if q<=45 else 3
  if partial:cmd=['./run',str(q)]
  else:
   narrow=out.resolve()/f'narrow{limit}'
   if not narrow.exists():
    body=Path('pack_high.cpp').read_text().replace('hi=min(10,min(',f'hi=min({limit},min(').replace('m<=10;m++',f'm<={limit};m++').replace('if(t<2||','if(t<5||').replace('if(argc<3||','if(argc<3||atoi(argv[2])==0||')
    cpp=narrow.with_suffix('.cpp')
    cpp.write_text(body)
    subprocess.run(['clang++','-std=c++17','-O3','-I',root,cpp,'-o',narrow],check=True)
   eps='1e-'+str(max(31,43-max(0,q-35)//2)) if limit==6 else '1e-39'
   cmd=[narrow,str(q),'0',eps]
  with (root/'top.in').open() as src,z.with_suffix('.partial').open('w') as f:
   for line in subprocess.check_output(['./top',str(q)],cwd=root,stdin=src,text=True).splitlines():
    if int(line.split()[5])<=limit:print(line,file=f)
   f.flush()
   subprocess.run(cmd,cwd=root,stdout=f,check=True)
  z.with_suffix('.partial').replace(z)
 return z

def join_load(mode,q,tier,prefix):
 dest=out/f'tier{tier}'
 dest.mkdir(exist_ok=True)
 inputname=out/f'input{q}'
 with inputname.open('w') as f:
  for line in open(source(q)):
   a=line.split();t,w,qq,k,e,m=map(int,a[:6])
   if m<=int(os.getenv('MAX_M','6')): print(*a[:6],max(0,11-(w.bit_length()-1)-t),grant(t,q,e),*a[6:],file=f)
 bank={(int(r['width']),int(r['q'])):float(__import__('fractions').Fraction(r['weight']))for r in csv.DictReader(open('alias29_high_totals.csv'))if r['role']!='endpoint'}
 ref={(int(x['width']),int(x['t']),int(x['m'])):float(x['price'])for x in csv.DictReader(open('pack_join_early.csv' if q<=34 else f'pack_high_narrow{q}.csv' if q<=45 else 'pack_high_large.csv'))if int(x['q'])==q}
 with (dest/f'{mode}{q}.log').open('w') as log:
  rows=subprocess.check_output([out/'pack_join',str(q),out/'coeff',inputname,prefix,str(tier)],stderr=log,text=True)
 charges=defaultdict(float)
 for line in rows.splitlines():
  t,w,_,m,v=line.split()
  charges[int(w),int(t),int(m)]+=float(v)
 data=defaultdict(float);base=defaultdict(float)
 with (dest/f'{mode}{q}.tsv').open('w') as f:
  for key,v in charges.items():
   w,t,m=key;weight=bank.get((w,q),0)
   data[t,m]+=weight*v;base[t,m]+=weight*ref[key]
   print(w,q,t,m,v,ref[key],file=f)
 print(mode,q,'cost',sum(data.values()),'ref',sum(base.values()),flush=True)
 print('triples',[(t,round(data[t,3]/base[t,3],3) if base[t,3] else 0) for t in range(4,27)],flush=True)

for mode in modes:
 prefix='pack_suffix'
 tier=q if mode!='old' else min(v for v in range(q,78) if Path(f'pack_suffix{v}_8.bin').exists())
 if mode!='old':
  prefix=str(out/(mode+'_'));tier=q
  p=out/f'{mode}{q}.bin'
  with p.open('wb') as f:
   for b in range(32,0,-4):
    for penalty in [3.,8.,15.]:
     for var in (False,True):
      for i in range(1,5):
       for a in range(q+2):
        A=slot(b+i,a,mode,var,float(mode.split("fixed")[1]) if "fixed" in mode else penalty)
        f.write(struct.pack('<i',len(A)))
        for key,v in A.items():f.write(struct.pack('<iiiid',*key,0,v))
  with p.open('rb') as f:subprocess.run([out/('full' if os.getenv('DROP_DISCOUNT') else 'pack_transfer'),str(q),prefix,'pack_rank_'],stdin=f,stdout=subprocess.DEVNULL,check=True)
 for bq in range(int(os.getenv('BOTTOM',q)),q+1):
  join_load(mode,bq,tier,prefix)
 if mode!='old' and os.getenv('DROP_BIN'):
  for x in range(4,33,4):Path(f'{prefix}{q}_{x}.bin').unlink()
  p.unlink()
