"""Replay the WPS memberships with all historical peaks, under two screens."""
from pathlib import Path
import runpy,sys
w=runpy.run_path(str(Path(__file__).with_name('WholeSpan2752.py')))
ctx=w['ctx']
G,M=2**30,2**20
data=ctx['lines'](sys.argv[-3],'c8b860633c9b304e58c6a38ea37edcb52a29f21e7620539a8ab81c0149757fda')
sample={l.split()[0]:max(map(int,l.split()[1:])) for l in data}
old={m:max(ctx['rss'][m],7*G) for m in ctx['g']}
delta={m:max(0,sample.get(m,0)-old[m]) for m in old}
for label,members in [('PC',w['pc']),('residual',w['live']),('other',old.keys()-w['live']-w['pc'].keys())]:
    print('group',label,len(set(members)&sample.keys()),sum(delta[m]>0 for m in members),sum(delta[m] for m in members)/G)
print('big',[(m,sample[m],w['pc'].get(m,0)/1000) for m in sorted(sample) if sample[m]>13*G])
for cap,pad in [(72,0),(64,13),(72,16),(64,25)]:
    packs,deps,peaks=ctx['plan'](12288,3*G-pad*M,cap,32*M)
    plus=[p+pad*M+sum(delta[m] for m in a) for p,a in zip(peaks,packs)]
    weak=[max(p+pad*M,max(sample.get(m,0) for m in a)) for p,a in zip(peaks,packs)]
    print('fail',pad,len(packs),sum(x>20*G for x in plus),max(plus),plus.index(max(plus)),sum(x>13*G for x in weak))
    for model in w['models']:
        work=[9400+sum(model[m] for m in a) for a in packs]
        solo=sum(t for t,v in zip(work,weak) if v+min(weak)>20*G)
        t=ctx['dispatch'](deps,weak,work,20*G)
        print('weak',pad,round(solo/1000,2),round(max(b for a,b in t.values())/1000,2),round((sum(work)+24211115.204+solo)/2000,2))
