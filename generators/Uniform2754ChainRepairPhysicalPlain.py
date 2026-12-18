"""Replace all q29–34 special prefix inputs by a direct grant through the cut.
Use dense/large through digit three. First build control and padded data as in Uniform2754ChainRepairPhysicalRisk.md.
"""
import argparse, csv, math, subprocess, sys
from pathlib import Path
from collections import defaultdict, Counter
from fractions import Fraction as F
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('control',type=Path)
parser.add_argument('work',type=Path)
parser.add_argument('--rebuild',action='store_true')
parser.add_argument('--output',type=Path)
args=parser.parse_args()
S,D=args.control,args.work
root=D/'prefix'
if args.rebuild:
    subprocess.run([sys.executable,'-B','pack_high_prep.py',root],check=True)
    subprocess.run(['clang++','-O3','-std=c++17','pack_high_top.cpp','-o',root/'top'],check=True)
    txt=Path('pack_high.cpp').read_text().replace('if(t<2||','if(t<5||').replace('if(argc<3||','if(argc<3||atoi(argv[2])==0||')
    (root/'plain.cpp').write_text(txt)
    subprocess.run(['clang++','-O3','-std=c++17','plain.cpp','-o','plain'],cwd=root,check=True)
    for q in range(29,35):
        t=33 if q<33 else 35
        f=root/f'generic{q}'
        with f.open('w') as out:
            with (root/'top.in').open() as inp:
                subprocess.run([root/'top',str(q)],stdin=inp,stdout=out,check=True)
            subprocess.run(['./plain',str(q),'0','1e-48'],cwd=root,stdout=out,check=True)
        g=root/f'plain{q}'
        with g.open('w') as out:
            for line in f.open():
                a=line.split()
                print(*a[:6],max(0,11-(int(a[1]).bit_length()-1)-int(a[0])),0,1,0,0,0,*a[6:],file=out)
        for name,coeff in [('plain',D/'dear'),('sym',S/'coeff')]:
            with (D/f'{name}{q}_{t}.txt').open('w')as out:
                subprocess.run([S/'pack_join',str(q),coeff,g,D/'pad',str(t)],stdout=out,check=True)
exec(Path('Uniform2754HighSourceOrbitDirect.py').read_text().split('def price(rule)')[0])
variants=('plain','sym')
costs={x:{} for x in variants}
for q in range(29,54):
    t=next(t for t in (33,35,38,41,44,46,50,54) if q<t)
    for name in variants:
        src=name if q<35 else ('high' if name=='plain' else 'flat')
        sums=defaultdict(float)
        for row in (D/f'{src}{q}_{t}.txt').open():
            h,w,r,m,a=row.split()
            k=int(w),int(r),int(h),int(m)
            sums[k]+=float(a)
        assert len(sums)==75*(8 if q<=34 else 4 if q<=45 else 1),(name,q,len(sums))
        for k,v in sums.items():
            if k in raw:costs[name][k]=1+math.ceil(F(str(v))*fees[k[:2]]*1025*1024)
tot=defaultdict(Counter)
for k,v in raw.items():
    u,q,h,m=k
    flat=min(a for n,a in v.items() if n in ('pack_high_large','pack_high_dense'))
    for name in variants:
        here=min(flat,costs[name].get(k,flat))
        for limit in (45,49,53):
            for size in (6,7,8,10):
                key=f'{name}Q{limit}M{size}'
                price=here if m<=size and q<=limit and h>=4 else flat
                tot[k[:2]][key]+=price
                tot['total'][key]+=price
    for idx in (k[:2],'total'):tot[idx]['reference']+=min(v.values())
assert tot['total']['reference']==853474933
for n,v in tot['total'].items():print(n,v,v/2**20,'gain',(853474933-v)/2**20)
if args.output:
    with args.output.open('x')as f:
        w=csv.writer(f,lineterminator='\n')
        names=['reference']+sorted(set(tot['total'])-{'reference'})
        w.writerow(['width','q']+[n+'Ticks' for n in names])
        loads=sorted(k for k in tot if isinstance(k,tuple))
        assert len(loads)==129
        for k in loads:w.writerow([*k,*[tot[k][n]for n in names]])

for limit in (45,49,53):
    d=F()
    for q in range(29,limit+1):
        eps=F(1,10**(48 if q<=34 else 43-(q-35)//2 if q<=45 else 39))
        d+=sum(x for (u,v),x in fees.items()if v==q)*eps*((7*(8+1)+3)*1941840+21*661779072)*8
    print('omitted through',limit,float(d))
