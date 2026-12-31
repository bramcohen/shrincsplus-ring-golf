"""Repartition the six common-prerequisite Shape jobs of the pruned plan."""
from pathlib import Path
import runpy,sys
assert any(a.startswith('--trim-product=') for a in sys.argv)
w=runpy.run_path(str(Path(__file__).with_name('WholeSpan2752.py')))
ctx=w['ctx']
G,M=2**30,2**20
g=ctx['g']
c={m:max(0,ctx['rss'][m]-7*G)+32*M+12288*ctx['resident'][m] for m in g}
root='Uniform2752FinalPProductFullLow'
shape=[root+'Shape'+str(i) for i in range(6)]
for m in shape:
    assert g[m]=={root+'Defs'}
    assert set(ctx['post'][m])=={root+'V2'}
def attempt(h):
    packs,_,_=ctx['plan'](12288,3*G-h*M,72,32*M)
    after=next(i for i,a in enumerate(packs) if root+'Defs' in a)
    P=[[m for m in a if m not in shape] for a in packs]
    P[after+1:after+1]=[[m] for m in shape]
    P=[a for a in P if a]
    ix={m:i for i,a in enumerate(P) for m in a}
    assert len(ix)==sum(map(len,P))==11974
    parents=[{ix[d] for m in a for d in g[m]}-{i} for i,a in enumerate(P)]
    peaks=[7*G+h*M+sum(c[m] for m in a) for a in P]
    ancestors=[]
    for i,ds in enumerate(parents):
        assert all(d<i for d in ds)
        ancestors.append(ds.union(*(ancestors[d] for d in ds)))
    isolated=[i for i,p in enumerate(peaks) if all(i==j or p+q>20*G or j in ancestors[i] or i in ancestors[j] for j,q in enumerate(peaks))]
    I=[ix[m] for m in shape]
    print('shape',h,len(P),I,[round(peaks[i]/G,6) for i in I])
    for model in w['models']:
        work=[9400+sum(model[m] for m in a) for a in P]
        idle=sum(work[i] for i in isolated)
        print('lower',h,len(isolated),round(idle/1000,3),(sum(work)+24211115.204+idle)/2000)
        times=ctx['dispatch'](parents,peaks,work,20*G)
        print('plain',h,round(max(t for s,t in times.values())/1000,2))
        # Reserve two consecutive pairs of lanes as one exclusive window.
        assert all(parents[i]==parents[I[0]] for i in I)
        duration=max(work[I[4]],sum(work[i] for i in I[:3]))+max(work[I[5]],work[I[3]])
        if max(peaks[I[4]]+max(peaks[i] for i in I[:3]),peaks[I[5]]+peaks[I[3]])>20*G:
            print('pair exceeds',h)
            continue
        def shrink(i):
            return i if i<I[0] else I[0] if i in I else i-5
        keep=[i for i in range(len(P)) if i not in I[1:]]
        pp=[{shrink(d) for d in parents[i]} for i in keep]
        mm=[20*G if i==I[0] else peaks[i] for i in keep]
        ww=[duration if i==I[0] else work[i] for i in keep]
        times=ctx['dispatch'](pp,mm,ww,20*G)
        print('paired',h,duration,round(max(t for s,t in times.values())/1000,2))
for h in (0,25,64,128):attempt(h)
