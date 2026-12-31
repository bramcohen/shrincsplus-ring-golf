"""Integrated sensitivity on the WB360 inventory. Same invocation as WholeBundles with --shard."""
from pathlib import Path
from collections import Counter
import runpy,sys,re
assert '--shard' in sys.argv
ctx=runpy.run_path(str(Path(__file__).with_name('WholeBundles2752.py')))
rows,sign,g,skip,lc,core,R,fixed,must,index=[ctx[k] for k in 'rows sign g skip lc core R fixed must index'.split()]
original=(rows.keys()-skip-lc)|(sign.keys()-skip)
live=(original&g.keys())|must|(g.keys()-core-R-{m for m in g if re.search('Chunk[0-9]+$',m)})
assert len(original)==10004
added=live-original
print('difference',len(original-live),len(added),len(live))
jobs={'P-20261229T232229-primary-capsplit2':'9c1dd1ff6',
      'P-20261230T032701-primary-capsplit3':'9c1dd1ff6',
      'P-20261230T150400-primary-a5lower2':'2d983209f'}
cost={m:(round(float(v['user'])*100),round(float(v['sys'])*100)) for m,v in rows.items() if v['cpu']!='-' and m not in sign}
times={}
for job,ref in jobs.items():
    blobs=index(ref)
    for path in (Path(sys.argv[3])/job).glob('*.log'):
        m=path.stem
        if m not in sign or sign[m]!=blobs.get(m) or not path.with_suffix('.olean').exists():continue
        data=path.read_bytes()
        values=re.findall(rb'([\d.]+) real\s+([\d.]+) user\s+([\d.]+) sys',data)
        if not values or b'error:' in data or b'error(' in data:continue
        u,s=(sum(round(float(t[i])*100) for t in values) for i in [1,2])
        times[m]=min(times.get(m,(10**12,)),(u+s,u,s))
cost.update({m:(u,s) for m,(_,u,s) in times.items()})
base=56804.815242
for label,scope in [('original',original),('live',live)]:
    pairs=[cost[m] for m in scope&cost.keys()]
    amount=len(scope)
    unknown=amount-len(pairs)
    print(label,amount,len(pairs),unknown,sum(a for a,b in pairs),sum(b for a,b in pairs))
    def total(n,a,b,tail):
        units=sum(max(0,u-a)+max(0,s-b) for u,s in pairs)
        extrap=units*amount/len(pairs) if tail else units+unknown*(max(0,358-a)+max(0,640-b))
        return base+(extrap+n*(a+b))/100
    for n in [360,378,517]:
        a,b=[sorted((v[i] for v in pairs),reverse=True)[int(n*len(pairs)/amount)] for i in (0,1)]
        print(n,a,b,*[round(v,3) for v in (total(n,300,640,False),total(n,300,640,True),total(n,a,b,True))])
    if label=='original':
        assert (len(pairs),sum(a for a,b in pairs),sum(b for a,b in pairs))==(1573,706072,1001404)
    else:
        assert (len(pairs),unknown)==(1442,8938)
        def optimum(n):
            a,b=[sorted((v[i] for v in pairs),reverse=True)[int(n*len(pairs)/amount)] for i in (0,1)]
            return total(n,a,b,True)
        for target in (68400,72000):
            lo,hi=0,1000
            while lo+1<hi:
                mid=(lo+hi)//2
                if optimum(mid)<=target:lo=mid
                else:hi=mid
            print('cap',target,lo,optimum(lo),optimum(hi))
            for n in (360,378):
                flat=total(n,300,640,False)
                empirical=total(n,300,640,True)
                print('allowance',target,n,(target-flat)/unknown+.58,(target-flat)/(empirical-flat))
