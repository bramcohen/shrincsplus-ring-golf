"""Bound all ordinary partitions with the revised additive peak screen."""
from pathlib import Path
import runpy,sys
w=runpy.run_path(str(Path(__file__).with_name('WholeSpan2752.py')))
ctx=w['ctx']
G,M=2**30,2**20
data=ctx['lines'](sys.argv[-3],'c8b860633c9b304e58c6a38ea37edcb52a29f21e7620539a8ab81c0149757fda')
sample={l.split()[0]:max(map(int,l.split()[1:])) for l in data}
old={m:max(ctx['rss'][m],7*G) for m in ctx['g']}
delta={m:max(0,sample.get(m,0)-old[m]) for m in old}
charge={m:old[m]-7*G+delta[m]+32*M+12288*ctx['resident'][m] for m in old}
def ceildiv(a,b):return (a+b-1)//b
for pad in (0,8,16,25,64,128):
    lim=3*G-pad*M
    large={m for m,c in charge.items() if c>lim}
    lower=len(large)+ceildiv(sum(c for c in charge.values() if c<=lim),lim)
    solo={m for m in large if charge[m]+min(charge.values())>2*lim}
    print('test',pad,len(large),lower,len(solo))
    for model in w['models']:
        body=sum(model.values())/1000+24211.115204
        lost=sum(model[m]/1000+9.40 for m in solo)
        print('bound',body,lost,(72000-body-lost)/9.4,(body+lost+9.4*lower)/2)
    if not pad:
        print(sorted(solo))
        print(sorted([(round(charge[m]/G,3),m) for m in large],reverse=True)[:15])
def minimum(pad):
    lim=3*G-pad
    return ceildiv(sum(min(c,lim) for c in charge.values()),lim)
lo,hi=0,128*M
while lo+1<hi:
    mid=(lo+hi)//2
    if minimum(mid)>709:hi=mid
    else:lo=mid
print('threshold',lo,hi,lo/M,minimum(lo),minimum(hi))
print('sums',sum(charge.values()),sum(min(c,3*G) for c in charge.values()))
print('forced',[(m,w['models'][1][m],charge[m]) for m in sorted(solo)])
print('range',min(charge.values()),max(charge.values()))
assert minimum(0)==701 and (lo,hi)==(39971959,39971960)
for h in (lo,hi):
    L=3*G-h
    assert sum(c>L for c in charge.values())==43
    print('boundary',h,sum(min(c,L) for c in charge.values())-709*L)
assert sum(w['models'][1].values())==36429880
assert sum(w['models'][1][m] for m in solo)==4656320
assert all(charge[m]>6*G for m in solo)
assert 60640995204+4693920000+710*9400000>72000000000
