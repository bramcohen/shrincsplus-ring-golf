"""How much per-process memory relief can change WPT670 isolation?"""
from pathlib import Path
import runpy,sys,csv
assert any(a.startswith('--trim-product=') for a in sys.argv)
w=runpy.run_path(str(Path(__file__).with_name('WholeSpan2752.py')))
ctx=w['ctx']
G,M=2**30,2**20
path=next(a.split('=',1)[1] for a in sys.argv if a.startswith('--external='))
data=ctx['lines'](path,'fd32da64eb1a57de3643b6594c6cda7c87924986ca05c098b586c437fd5d7dea')
via={r['module'] for r in csv.DictReader(data,delimiter='\t') if r['viaMathlib']=='1'}
packs,deps,peaks=ctx['plan'](12288,3*G,72,32*M)
anc=[]
affected=[]
for i,ds in enumerate(deps):
    anc.append(ds.union(*(anc[j] for j in ds)))
    affected.append(int(bool(via.intersection(packs[i])) or any(affected[j] for j in ds)))
print('affected',sum(affected))
assert len(packs)==670 and sum(affected)==667
def threshold(i,j):
    excess=max(0,peaks[i]+peaks[j]-20*G)
    n=affected[i]+affected[j]
    return (excess+n-1)//n if n else (0 if not excess else 20*G)
starts=[min((threshold(i,j),j) for j in range(670) if i!=j and i not in anc[j] and j not in anc[i]) for i in range(670)]
work=[9400+sum(w['models'][1][m] for m in a) for a in packs]
for i,(x,j) in enumerate(starts):
    if x:print('free',i,j,x,x/M,work[i],packs[i][0])
for credit in (0,530):
    t=[v-credit*a for v,a in zip(work,affected)]
    for x in sorted(set(u for u,j in starts)):
        idle=sum(v for v,(u,j) in zip(t,starts) if u>x)
        lower=(sum(t)+24211115.204+idle)/2000
        print('test',credit,x,lower)
        if lower<=36000:break
for x in (0,64,128,256,384,512,768,1024,1536,2048):
    p=[z-a*x*M for z,a in zip(peaks,affected)]
    out=ctx['dispatch'](deps,p,work,20*G)
    print('wall',x,max(t for s,t in out.values())/1000)
