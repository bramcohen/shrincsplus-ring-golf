"""Prune the seven GateVerdict prefixes and reprice the residual graph."""
from pathlib import Path
import runpy,sys
assert any(a.startswith('--trim-product=') for a in sys.argv)
w=runpy.run_path(str(Path(__file__).with_name('WholeSpan2752.py')))
ctx=w['ctx']
G,M=2**30,2**20
charge={m:max(0,ctx['rss'][m]-7*G)+32*M+12288*ctx['resident'][m] for m in ctx['g']}
assert len(charge)==11974
def lower(h):
    L=3*G-h
    return (sum(min(c,L) for c in charge.values())+L-1)//L
lo,hi=0,512*M
while lo+1<hi:
    mid=(lo+hi)//2
    if lower(mid)>709:hi=mid
    else:lo=mid
print('threshold',lo,hi,lo/M,lower(lo),lower(hi))
assert lo==246370521 and hi==246370522
assert not (ctx['removed'] & (w['live']|w['pc'].keys()))
assert len(ctx['steps'])==462 and sum(ctx['projected'][m] for m in ctx['steps'])==1553680
for h in (0,25,64,128,192):
    print('bound',h,lower(h*M))
    w['trial'](72,h,True)
    packs,parents,peaks=ctx['plan'](12288,3*G-h*M,72,32*M)
    peaks=[p+h*M for p in peaks]
    solo=[a for a,p in zip(packs,peaks) if p+min(peaks)>20*G]
    lost=sum(9400+sum(w['models'][1][m] for m in a) for a in solo)
    assert all(len(a)==1 for a in solo)
    print('solo',h,len(solo),min(peaks),lost,(60640995.204+9400*len(packs)+lost)/2000)
    # Propagate all ancestors over the certified bundle order.
    ancestors=[]
    for i,ds in enumerate(parents):
        assert all(d<i for d in ds)
        ancestors.append(ds.union(*(ancestors[d] for d in ds)))
    forced=[]
    for i,p in enumerate(peaks):
        if all(i==j or p+q>20*G or j in ancestors[i] or i in ancestors[j]
               for j,q in enumerate(peaks)):
            forced.append(i)
    witness={'TopAllowanceCheck'}|{'Uniform2752FinalPProduct'+k for k in
        ('ScalarCellsA','ScalarCellsB','ScalarCellsD','FullLowShape4','FullLowShape5')}
    six=[i for i in forced if len(packs[i])==1 and packs[i][0] in witness]
    assert len(six)==6
    for label,indices in [('six',six),('all',forced)]:
        idle=sum(9400+sum(w['models'][1][m] for m in packs[i]) for i in indices)
        print('isolated',h,label,len(indices),idle,(60640995.204+9400*len(packs)+idle)/2000,six)
    for i in six:
        if 'Shape' in packs[i][0]:
            fits={j for j,q in enumerate(peaks) if peaks[i]+q<=20*G}
            print('shape',i,packs[i][0],len(fits),min(fits,default=-1),
                  sum(i in ancestors[j] for j in fits),w['models'][1][packs[i][0]])
