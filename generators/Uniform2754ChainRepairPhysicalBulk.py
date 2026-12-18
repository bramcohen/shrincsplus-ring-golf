"""Apply the same padded suffix to all projected early complete cells.
Requires the scratch control and padded data from PhysicalPlain.py.
--rebuild regenerates marked polynomial moments and the two-step q60 suffix.
Prices are floating models. No changes to any official price table.
"""
import argparse,subprocess,sys,csv,math
from collections import Counter,defaultdict
from fractions import Fraction as F
from functools import cache
from pathlib import Path
import numpy as np
from unified_small import g
from pack_high_first import first

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('control',type=Path)
parser.add_argument('work',type=Path)
parser.add_argument('--output',type=Path)
parser.add_argument('--rebuild',action='store_true')
args=parser.parse_args()
D=args.work
def build():
    src=Path('pack_complete.cpp').read_text()
    tgt='for(int t=15;t<=26;t++)for(double e:{.5,.75,.875,1.})'
    assert tgt in src
    s=src.replace(tgt,'for(int t=15;t<=26;t++)for(int e=-1;e<=t-15;e++)')
    s=s.replace('double x=pow((1<<max(0,t+j-25))-1,e);',
        'double x=e<0||j<=e+26-t ? (1<<max(0,t+j-25))-1:0;')
    s=s.replace('+=y*x;', '+=y*(e<0&&!r&&x?1:x);').replace('+=y*v*x;', '+=y*v*(e<0&&!r&&x?1:x);')
    (D/'mark.cpp').write_text(s)
    subprocess.run(['clang++','-std=c++17','-O3',D/'mark.cpp','-o',D/'mark'],check=True)
    for i in range(7):
        with (D/f'mark{i}.txt').open('w')as f:subprocess.run([D/'mark',str(i)],stdout=f,check=True)
    tmp=(D/'merge.cpp').read_text().replace('for(int b=32;b>=4;b-=4)','for(int b=32;b>=28;b-=4)')
    cpp=D/'later.cpp'
    cpp.write_text(tmp)
    subprocess.run(['clang++','-std=c++17','-O3',cpp,'-o',D/'later'],check=True)
    slot=Path('Uniform2754ChainRepairPhysicalHybrid.py').read_text().split("  with p.open('rb') as f:subprocess.run")[0]
    sys.argv=['script',str(D),'60','4fracoldskip']
    exec(slot.replace('range(32,0,-4)','range(32,27,-4)'),dict(__name__='__main__'))
    with (D/'4fracoldskip60.bin').open('rb') as f:
        subprocess.run([D/'later','60',D/'pad','pack_rank_'],stdin=f,check=True)
if args.rebuild:build()
# Read direct grant forecasts by cell, before taking any minima.
ns={}
sys.argv=['script',str(args.control),str(D)]
exec(Path('Uniform2754ChainRepairPhysicalPlain.py').read_text().split('tot=defaultdict')[0],ns)
raw,fees,costs=ns['raw'],ns['fees'],ns['costs']

@cache
def census(tier):
    out={}
    n=tier+2
    fac=np.array([float(math.factorial(i))for i in range(n)])
    tab=np.fromfile('pack_rank_terminal.bin','<f8').reshape(79,79)
    out[36]=np.zeros(n)
    for k in range(n):out[36][k:]+=tab[k,:n-k]/fac[k]
    for b in ([32,28] if tier==60 else []if tier==73 else [32,28,24,20,16,12]):
        z=np.zeros(n)
        with (D/f'pad{tier}_{b}.bin').open('rb')as f:
            while True:
                a=np.fromfile(f,dtype=[('i','<u8'),('p','<f8')],count=262144)
                if not len(a):break
                i=a['i'].copy()
                h=np.zeros(len(a),'i4')
                for _ in range(4):
                    h+=(i%n).astype('i4')
                    i//=n
                h+=i.astype('i4')
                z+=np.bincount(h,weights=a['p']/fac[i],minlength=n)
        assert z.any() and np.isfinite(z).all() and (z>=0).all()
        out[b]=z
    return out

mom={}
for f in [Path('high_extend_normmom.txt'),*Path('.').glob('pack_high_more*.txt')]:
    for a in map(str.split,f.open()):mom[tuple(map(int,a[:3]))]=np.array(a[3:],float)
# Divide by a lower bound on the largest marked excess. A threshold
# polynomial counts terms whose largest positive level is <= h+1.
cuts={'exactMax':tuple(range(1,12)),'twoBins':(1,5),'threeBins':(1,3,6)}
@cache
def rawMarkers(age):
    P={name:np.zeros((11,3,78,78))for name in [*cuts,'firstFree']}
    for line in (D/f'mark{age}.txt').open():
        t,e,c,k,*v=line.split()
        a=int(t)-15
        h=int(e)
        if a>10:continue
        key=(a,int(c),int(k),slice(len(v)))
        if h<0:
            P['firstFree'][key]=v
            continue
        for name,levels in cuts.items():
            for i,lo in enumerate(levels):
                if lo>max(1,a):break
                nxt=levels[i+1] if i+1<len(levels) else 99
                if nxt>a:
                    if h==a:P[name][key]+=np.array(v,float)/(2**lo-1)
                elif h==nxt-2:
                    P[name][key]+=(1/(2**lo-1)-1/(2**nxt-1))*np.array(v,float)
    for A in P.values():
        A[:,:,:,1]=0
        assert np.allclose(A[:,:,:,0],P['firstFree'][0,:,:,0])
        assert np.all(P['exactMax']<=1.00001*A)
    return P

res=defaultdict(Counter)
for q in range(29,74):
    R=np.array([[math.perm(h,r)/math.perm(q,r)for h in range(q+1)]for r in range(q+1)])
    tier=next(x for x in (33,35,38,41,44,46,50,54,60,73) if x>q or (x>=60 and x>=q))
    T=census(tier)
    for t in range(1,27):
        V={}
        for b,z in T.items():
            d=b-t
            if d<10:continue
            V[b]=R@(z[:q+1]*np.array([math.perm(q,h)*2.**(-min(d,11)*h)for h in range(q+1)]))
        for u in (16,32,64):
            if (u,q)not in fees:continue
            arrays=rawMarkers(max(0,11-(u.bit_length()-1)-t))
            mult=np.array(first(u,q),float)if t==1 else mom[u,q,t]*g(u,t)**np.arange(q+1)
            charges={}
            for name,A in arrays.items():
                # Dropping everything except the final guard contact allows 2q sites.
                p=A[0,:,:q+1,0]*(2*q/2048)
                for b,v in V.items():
                    idx=min(10,max(0,t+21-b))
                    ratio=2049/1024 if b-t==10 else 1
                    p=np.minimum(p,ratio*(A[idx,:,:q+1,:q+1]@v))
                z=np.zeros(q+3)
                for c in range(3):z[c:c+q+1]+=p[c]*mult/1024**c
                charges[name]=z
            for m in range(3,12):
                k=(u,q,t,m)
                flat=min(a for n,a in raw[k].items() if n in ('pack_high_large','pack_high_dense'))
                ordered=costs['plain'].get(k,10**50) if t>=4 and m<=8 else 10**50
                alt={'reference':min(raw[k].values()),'plain':min(ordered,flat)}
                for name,row in charges.items():
                    z=row[m] if m<11 else 2*sum(row[m:])
                    tk=1+math.ceil(F(str(z))*F(2049,2048)*fees[u,q]*1025*1024)
                    alt[name]=min(ordered,tk)
                for tag in (k[:2],'total','upper' if q>=54 else 'lower','tail' if m==11 else 'small'):
                    res[tag].update(alt)
assert res['total']['reference']==853474933
assert res['total']['plain']==891421404
for group in ('total','upper','lower','tail','small'):
    for n,v in res[group].items():print(group,n,v,v/2**20,'gain',(res[group]['reference']-v)/2**20)
if args.output:
    with args.output.open('x')as f:
        w=csv.writer(f,lineterminator='\n')
        names=list(res['total'])
        w.writerow(['width','q']+[n+'Ticks' for n in names])
        loads=sorted(k for k in res if isinstance(k,tuple))
        assert len(loads)==129
        for k in loads:w.writerow([*k,*[res[k][n]for n in names]])
