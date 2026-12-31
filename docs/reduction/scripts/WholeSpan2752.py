"""Test tighter packing budgets on the partial TR14 and PC work."""
import csv, hashlib, re, runpy, sys
from pathlib import Path
wt=runpy.run_path(str(Path(__file__).with_name('WholeTime2752.py')))
ctx=wt['ctx']
g=ctx['g']
G,M=1<<30,1<<20
assert '--pc' in sys.argv
live=wt['live']
seen=wt['cost'].copy()
for line in Path(ctx['refresh']).read_text().splitlines():
    m,c,u,s,r=line.split()
    seen[m]=(int(u),int(s))
def charge(m):
    u,s=seen[m]
    return max(0,u-300)+max(0,s-640)
data=ctx['lines'](sys.argv[-1],'cad502af43e3f09f97cff8c3076365ffa4ee0718f67e2fbc71c75d20bf0c8ec8')
groups=[{} for _ in range(4)]
for row in csv.DictReader(data,delimiter='\t'):
    if row['retained']=='1':
        m=row['module']
        k=0 if not re.search(r'Cell\d',m) else 1 if m.endswith('StepG') else 2 if 'Step' in m else 3
        groups[k][m]=round(float(row['cpu'])*100)
pc={}
for group,total in zip(groups,[8930180,3199815,13347965,1974120]):
    for m,v in group.items():pc[m]=total*v/sum(group.values())
assert len(pc)==589 and not live&pc.keys() and pc.keys()<=g.keys()
def model(flat):
    bill=dict(pc)
    for group in (wt['added'],ctx['sign'].keys()-wt['added'],ctx['R'],ctx['fixed'].keys()):
        cohort=live&group
        known=cohort&seen.keys()
        mean=58 if flat else sum(map(charge,known))/len(known)
        for m in cohort:bill[m]=10*(charge(m) if m in known else mean)
    assert bill.keys()==live|pc.keys()
    return {m:bill.get(m,0) for m in g}
models=[model(False),model(True)]
def trial(cap,gap,export=False):
    packs,parents,peaks=ctx['plan'](12288,3*G-gap*M,cap,32*M)
    peaks=[v+gap*M for v in peaks]
    finish=[]
    for model in models:
        work=[9400+sum(model[m] for m in a) for a in packs]
        times=ctx['dispatch'](parents,peaks,work,20*G)
        finish.append(round(max(t for s,t in times.values())/1000,2))
    print('trial',cap,gap,len(packs),*finish)
    if not export:return
    weight=[sum(ctx['weight'][m] for m in a) for a in packs]
    times=ctx['dispatch'](parents,peaks,weight,20*G)
    if gap==0 and not ctx.get('trim'):
        for extra in (1,2,4,8,16,32):
            ctx['dispatch'](parents,[v+extra*M for v in peaks],weight,20*G)
        return
    output=[]
    for i,a in enumerate(packs):
        deps=' '.join(f'B{d:03d}' for d in sorted(parents[i]))
        n=sum(ctx['sizes'][m] for m in a)
        output.append(f'B{i:03d}\t{times[i][0]}\t{times[i][1]}\t{peaks[i]}\t{n}\t{deps}\t'+' '.join(a)+'\n')
    data=''.join(output).encode()
    print('digest',hashlib.sha256(data).hexdigest())
    Path(sys.argv[-2]+f'.{len(packs)}.tsv').write_bytes(data)

if not ctx.get('trim'):
    trial(72,0,True)
    for cap,gap in [(64,13),(72,16),(64,25)]:
        trial(cap,gap,True)
if '--sweep' in sys.argv:
    for cap in (56,64,72):
        for gap in range(8,29):
            trial(cap,gap)
