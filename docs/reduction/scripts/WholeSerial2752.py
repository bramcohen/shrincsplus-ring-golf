"""One process at a time, with isolated heavy certificates and two available CPUs."""
from pathlib import Path
from hashlib import sha256
import runpy,sys,heapq
assert any(a.startswith('--trim-product=') for a in sys.argv)
w=runpy.run_path(str(Path(__file__).with_name('WholeSpan2752.py')))
ctx=w['ctx']
g,post=ctx['g'],ctx['post']
G,M=2**30,2**20
prefix='Uniform2752FinalPProduct'
censored={prefix+'ScalarCellsC':16823975936,prefix+'ScalarCellsE':16777691136}
cost={m:max(0,max(ctx['rss'][m],censored.get(m,0))-7*G)+32*M+12288*ctx['resident'][m] for m in g}
def run(threshold,cap,limit):
    single={m for m in g if cost[m]>=threshold*G or m.startswith((prefix+'ScalarCells',prefix+'FullLowShape'))}
    pending={m:len(ds) for m,ds in g.items()}
    ready=[]
    def push(m):
        heapq.heappush(ready,(-ctx['bottom'][m],m))
    for m in pending:
        if not pending[m]:push(m)
    P=[]
    while ready:
        group=[]
        load=0
        skipped=[]
        while ready:
            rank,m=heapq.heappop(ready)
            if group and (m in single or load+cost[m]>limit*G):
                skipped.append((rank,m))
                continue
            group.append(m)
            load+=cost[m]
            for k in post[m]:
                pending[k]-=1
                if pending[k]==0:push(k)
            if m in single or len(group)>=cap or load+32*M>limit*G:break
        for t in skipped:heapq.heappush(ready,t)
        P.append(group)
    ix={m:(i,j) for i,a in enumerate(P) for j,m in enumerate(a)}
    assert len(ix)==len(g)==sum(map(len,P))==11974
    assert all(ix[v]<ix[m] for m in g for v in g[m])
    assert all(len(P[ix[m][0]])==1 for m in single)
    peaks=[7*G+sum(cost[m] for m in a) for a in P]
    assert max(peaks)<=20*G
    data=[]
    for i,a in enumerate(P):
        ds=sorted({ix[v][0] for m in a for v in g[m]}-{i})
        data.append(f'B{i:03d}\t{int(a[0] in single)}\t{peaks[i]}\t{sum(ctx["sizes"][m] for m in a)}\t'+' '.join(f'B{k:03d}' for k in ds)+'\t'+' '.join(a)+'\n')
    data=''.join(data).encode()
    print('plan',threshold,cap,limit,len(single),len(P),max(peaks),max(sum(ctx['sizes'][m] for m in a) for a in P),sum(len(a)==1 for a in P))
    for model in w['models']:
        body=sum(model.values())/1000+24211.115204
        solo=sum(model[m] for m in sorted(single))/1000
        startup=9.4*len(P)
        print('price',round(body,6),round(solo,3),round(startup,3),round(body+startup,3),round(body/(36000-startup),6),round(2*(36000-startup)-body,3),round(startup+solo+(body-solo)/2,3))
    print('digest',sha256(data).hexdigest())
    Path(sys.argv[-2]+f'.{len(P)}.tsv').write_bytes(data)
if __name__=='__main__':
    for args in [(2,72,10),(3,72,10),(2,72,6),(3,72,6)]:run(*args)
