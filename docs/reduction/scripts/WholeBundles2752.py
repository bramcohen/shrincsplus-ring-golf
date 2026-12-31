"""Compile a candidate dependency order from frozen source inventories without Lean."""
from pathlib import Path
from functools import cache
import csv, hashlib, re, subprocess, sys
from collections import defaultdict
sys.path.insert(0,str(Path.cwd()/'tools'))
from build import header_imports, EXTERNAL_ROOTS

folder = Path(sys.argv[1])
def lines(p,h):
    data=Path(p).read_bytes()
    assert hashlib.sha256(data).hexdigest()==h
    return data.decode().splitlines()

def git(*args):
    return subprocess.check_output(['git',*args],text=True)

fixed = {m:d.split() for m,d in csv.reader(lines(folder/'graph.tsv',
    'e926aea76d2a81cb516b8241fb8d4cf8cab6ecbd74ca9e7223985ee68f9ce5fc'),delimiter='\t')}
sizes = {m:int(n) for m,n,_ in csv.reader(lines(folder/'sizes.tsv',
    '430bf47e3e789fffa19e2c315da9b6a3e0c020190e531a96d465ed75f369cf13')[1:],delimiter='\t')}
rows = {r['name']:r for r in csv.DictReader(lines(folder/'rest8847.tsv',
    'e3fe11f18badec5ad3e9c09d2a749ad83dfd2b16a2a24786014f67636a038dce'),delimiter='\t')}
sign = {m:h for role,m,h,n in map(str.split,lines(sys.argv[2],
    'a7ccdeff471d087ecff867fe29232732b3f3d423860b73d6f26ee9b54d75e4ce')) if role!='extra'}
extra = {m:h for m,g,h,n in map(str.split,lines(folder/'extra.tsv',
    'a8ac5a0499af5c70b06d93211b521f65e1f606bfda6679482171a5431d8d8efa'))}
R = rows.keys()-fixed.keys()-sign.keys()
assert len(R)==500 and R<=extra.keys()
skip = set(git('show','090ff7f46:docs/reduction/scripts/SignerBypass2752.txt').split())
redirect = dict(Uniform2752OwnerStops='Uniform2752CarryPath', HT3LaunchImageCalls='HT3LaunchCallTrace',
                Uniform2752JoinLeafDet='Uniform2752JoinLeafBuild')
main='339386afd172a8757d2d44c12a1465f0d8a734ff'
def index(ref):
    return {l.split()[3][4:-5].replace('/','.'):l.split()[2] for l in
            git('ls-tree','-r',ref,'src/').splitlines() if l.endswith('.lean')}

obj=index('275c88ebb605329223b4c80f3c66d8c7bc2da1bd')|index(main)
prices={r['module']:int(r['bytes']) for r in csv.DictReader(git('show',main+':tables/EXCLUDED.csv').splitlines())}
reader=subprocess.Popen(['git','cat-file','--batch'],stdin=subprocess.PIPE,stdout=subprocess.PIPE)
missing=set()
def read(h):
    reader.stdin.write((h+'\n').encode())
    reader.stdin.flush()
    data=reader.stdout.read(int(reader.stdout.readline().split()[2]))
    assert reader.stdout.read(1)==b'\n'
    return data

@cache
def deps(m):
    if m in fixed:return fixed[m]
    if m not in obj:
        missing.add(m)
        sizes[m]=prices.get(m,0)
        return []
    data=read(obj[m])
    sizes[m]=len(data)
    return [redirect.get(v,v) if m in sign else v for v in header_imports(data.decode())
            if v.partition('.')[0] not in EXTERNAL_ROOTS]

def reach(roots):
    todo=list(roots)
    while todo:
        m=todo.pop()
        if m in graph:continue
        p='Uniform2754ChainRadiusProofJoint'
        shift=p+'Shift'
        d=deps(m)
        edit = {'OwnerLift22':'Owner22 Upper Bulk','Bulk':'Sparse',
                'Owner22':'HotPaid','HotPaid':'HotSpan','HotSpan':'Sparse',
                'OwnerLedger':'OwnerUnmuted OwnerBookMenu','OwnerMerge22':'OwnerFamily',
                'LaneCore':'Sparse'}
        if m=='Uniform2752LocalFourNatural':d=[shift+'Deck','Uniform2754ChainBandsPosted']+d[1:]
        if m=='Uniform2754ChainWarmProofTraceTotal':
            d=['Uniform2754ChainWarmProofFourPrice','Uniform2754ChainWarmProofTraceReduction']
        if m.startswith(p) and m[len(p):] in edit:d=[p+x for x in edit[m[len(p):]].split()]
        if m==p+'Monotone':d=[x for x in d if x!=p+'Receipt22']
        if m in (shift+'ModeKernel',shift+'BroadKernel'):d=[x for x in d if x!='Uniform2754ChainPrefixProofCell']
        if m==shift+'LightJoined':d=d[:1]+['Uniform2752WalkGuardGrid']
        if m=='Uniform2754LightLargeTickets':d=['Uniform2754LightJoinedSplit']
        if m=='SourceWalkGrid2752':d=d[:3]
        if m=='Uniform2752NonceDirectGate': d=['Uniform2752NonceReaderPopulation' if x=='ReaderPopulation' else x for x in d]
        graph[m]=set(d)
        todo.extend(d)
graph={}
reach(['SecurityBands2752','SecurityClose2752','SourceFinalCheck2752'])
base=set(graph)
print('base',len(base),len(base-fixed.keys()),sorted(missing))
assert not sign.keys()&base
obj.update(sign)
reach(sign)
print('sign',len(graph)-len(base),len(graph.keys()-base-sign.keys()))
core=set(graph)
print('R',len(R),len(R&core),len(R&obj.keys()))
obj=index('a2a21a3d0')|index('11712f7af')|obj;obj.update({m:h for m,h in extra.items() if m not in core})
reach(R)
print('other',len(graph)-len(core),len(missing),sorted(missing)[:15],sorted(graph.keys()-core-R)[:14])
assert len(base)==9054 and len(core)==11131 and len(graph)==12230
assert len(missing)==4 and missing<=prices.keys()
reader.stdin.close()
assert reader.wait()==0
must=set()
todo=list(set().union(*(graph[m] for m in graph.keys()-core))&skip)
while todo:
    m=todo.pop()
    if m not in must:
        must.add(m)
        todo.extend(graph[m]&skip)
print('restore',sorted(must),sum(sizes[m] for m in must))
lc = {m for m in rows if m.startswith('Uniform2754Load')}
lc |= {'Uniform2754'+s for s in ('Certified ReplayVerified15 ReplayVerified16 ReplayVerified19 ReplayVerified20 ReplayVerified21 FinalJoined21 FinalDirect21 FinalSlips21 FinalCalibrated21 FinalDispatch21 FinalReviewed21 FinalForest ReplayForecast TightLedger ReplayLedger FinalPooled FinalExact').split()}
assert len(lc)==124
omit=set() if '--keep' in sys.argv else (skip-must)|lc
trim=next((a.split('=',1)[1] for a in sys.argv if a.startswith('--trim-product=')),None)
if trim:
    assert '--pc' in sys.argv
    pattern=re.compile(r'(?:Uniform2752FinalPProductCell|ProductScalar)(?:6_16|7_16|8_16|9_32|10_32|11_32|26_32)(?![0-9])')
    removed={m for m in graph if pattern.match(m)}
    assert len(removed)==101 and removed<=fixed.keys() and not removed&omit
    print('rewire',sorted(m for m in graph.keys()-removed if graph[m]&removed))
    omit=omit|removed
@cache
def front(m):
    if m not in omit:return {m}
    return set().union(*(front(d) for d in graph[m]))
g={m:set().union(*(front(d) for d in ds)) for m,ds in graph.items() if m not in omit}
print('graph',len(g),sum(map(len,g.values())),sum(sizes[m] for m in g))
vis=set()
order=[]
def visit(m):
    if m in vis:return
    vis.add(m)
    for d in sorted(g[m]):visit(d)
    order.append(m)
for m in sorted(g):visit(m)
position={m:i for i,m in enumerate(order)}
print('inversions',[(m,d) for m in order for d in sorted(g[m]) if position[m]<=position[d]][:10])
G=1<<30
M=1<<20
rss=defaultdict(int)
for l in lines(folder/'detail','de2a9ec0c893e3cd85cccb407e78fcfa6240cbe494635e3567020801b85d7a46'):
    _,m,t,r=l.split()
    rss[m]=max(rss[m],int(r))
for m,v in rows.items():rss[m]=max(rss[m],int(v['rss_B']))
for l in lines(folder/'rss.tsv','fe8560c46664c78933de4fd3d81a635e009e2368748a51ec2e2236baf4668adf'):
    m,r=l.split()
    rss[m]=max(rss[m],int(r))
def signer_peaks(builds):
    jobs = {'P-20261229T232229-primary-capsplit2':'9c1dd1ff6',
            'P-20261230T032701-primary-capsplit3':'9c1dd1ff6',
            'P-20261230T150400-primary-a5lower2':'2d983209f'}
    hits={}
    for job,ref in jobs.items():
        blobs=index(ref)
        for path in (builds/job).glob('*.log'):
            m=path.stem
            if m not in sign or sign[m]!=blobs.get(m) or not path.with_suffix('.olean').exists():continue
            data=path.read_bytes()
            values=re.findall(rb'(\d+)\s+maximum resident set size',data)
            if values and b'error:' not in data and b'error(' not in data:
                hits[m]=max(hits.get(m,0),max(map(int,values)))
    digest=hashlib.sha256(''.join(f'{m} {hits[m]}\n' for m in sorted(hits)).encode()).hexdigest()
    assert digest=='a8e9d85a451ccc2d2196b72c18680b9830c228aaf18483404040cc0104ba206b'
    print('signer RSS',len(hits),digest,max(hits.values())/G)
    for m,x in hits.items():rss[m]=max(rss[m],x)
signer_peaks(Path(sys.argv[3]))
refresh=next((a.split('=',1)[1] for a in sys.argv if a.startswith('--update=')),None)
if refresh:
    for row in lines(refresh,'2a1e4347006a3d23580e366352ce12c0d29814298e0de9de3e78b4776f581c65'):
        m,c,u,s,r=row.split()
        assert m in g
        rss[m]=max(rss[m],int(r))
if trim:
    for line in lines(trim,'c8b860633c9b304e58c6a38ea37edcb52a29f21e7620539a8ab81c0149757fda'):
        m,*values=line.split()
        rss[m]=max(rss[m],max(map(int,values)))
print('measured',sum(rss[m]>0 for m in g),sum(rss[m]>7*G for m in g),sum(max(0,rss[m]-7*G) for m in g)/G)
print('top',sorted([(round(rss[m]/G,3),m) for m in g],reverse=True)[:9])
print('raw',len(graph),sum(sizes[m] for m in graph),len(g.keys()-core))
# Source-aligned shards for the six large numerical files.
chunks=set()
def split_tables():
    prefix='Uniform2754RimArithmetic'
    product='Uniform2752FinalPProduct'
    specs=[
        (prefix+'EndExact78Closed2752',r'^  \[',79),
        (prefix+'FusionEarly34DataClosed2752',r'^private def g',280),
        (prefix+'EndIntervalFresh28',r'^private def g',232),
        ('Alias29CachedRows',r'^def tab\d+ : Cache',41),
        (product+'FullLowDefs',r'^/-- Balanced depth|^    \(\.node ',None),
        (product+'EBankDefs',r'^  \| \d+, \d+, \d+, \d+ => \[',234)]
    for m,pattern,count in specs:
        text=git('show','315d20a4c:src/'+m+'.lean')
        assert len(text.encode())==sizes[m]
        hits=list(re.finditer(pattern,text,re.M))
        if count is None:
            hits=[hit for hit in hits if hit[0].startswith('/') or 8245<text.count('\n',0,hit.start())+1<16439]
        assert len(hits)==(8 if count is None else count)
        offsets=[len(text[:h.start()].encode()) for h in hits]+[sizes[m]]
        ends=[0]
        for i,end in enumerate(offsets):
            if end-ends[-1]>265000:
                assert i and offsets[i-1]>ends[-1]
                ends.append(offsets[i-1])
        ends.append(sizes[m])
        print('boundaries',m,[(offsets.index(v),v) for v in ends[1:]])
        old=g[m].copy()
        for i,(lo,hi) in enumerate(zip(ends,ends[1:])):
            key=m if hi==ends[-1] else m+'Chunk'+str(i)
            sizes[key]=hi-lo+2048
            if key!=m:
                chunks.add(key)
                assert key not in g
                g[key]=old.copy()
                if i:g[key].add(m+'Chunk0')
                g[m].add(key)
shard='--shard' in sys.argv
if shard:
    assert '--keep' not in sys.argv
    split_tables()
else:
    # Split before complete rows, leaving both original validation theorems in their old files.
    for end,token,index in [('EndExact78Closed2752','  [',26),('FusionEarly34DataClosed2752','private def g',140)]:
        m='Uniform2754RimArithmetic'+end
        text=git('show','315d20a4c:src/'+m+'.lean')
        assert len(text.encode())==sizes[m]
        offsets=[hit.start() for hit in re.finditer('^'+re.escape(token),text,re.M)]
        assert len(offsets)==(79 if index==26 else 280)
        prefix=m+'Head'
        assert prefix not in g
        sizes[prefix]=len(text[:offsets[index]].encode())+1024
        sizes[m]-=sizes[prefix]-2048
        g[prefix]=g[m].copy()
        g[m].add(prefix)
        print('split',m,sizes[prefix],sizes[m])
order.clear()
vis.clear()
for m in sorted(g):visit(m)
position={m:i for i,m in enumerate(order)}
assert all(position[m]>position[d] for m in order for d in g[m])
post=defaultdict(list)
for m in order:
    for d in g[m]:post[d].append(m)
import heapq
# Scheduling work is a relative priority, not a timing claim.
weight={m:1+sizes[m]//6000+max(0,rss[m]-7*G)//(128*M) for m in g}
bottom={}
for m in reversed(order):
    bottom[m]=weight[m]+max((bottom[k] for k in post[m]),default=0)

resident=sizes.copy()
packed=next((a.split('=',1)[1] for a in sys.argv if a.startswith('--packed=')),None)
if '--pc' in sys.argv:assert packed
if packed:
    assert shard and refresh
    projected={m:int(n) for m,n in map(str.split,lines(packed,
        '3290c67306bd7bdfb0f9eef3d634944e4b2083feddc8dbfce4ab7f747ea06075'))}
    assert projected.keys()==fixed.keys()
    steps=sorted(m for m in projected if re.fullmatch(r'Uniform2752FinalPProductCell\d+_\d+Step[A-G][12]?[ab]?',m))
    total=sum(projected[m] for m in steps)
    assert total==3476094 and len(steps)==524
    def distribute(keys,weights,target):
        denom=sum(weights)
        acc=0
        for m,w in zip(keys,weights,strict=True):
            yield m, ((acc+w)*target)//denom-(acc*target)//denom
            acc+=w
    if '--pc' in sys.argv:
        if trim:
            steps=[m for m in steps if m in g]
            print('trim steps',len(steps),sum(projected[m] for m in steps))
        projected.update(distribute(steps,[projected[m] for m in steps],1553680))
    for m in sorted(fixed.keys()&g.keys()):
        family=sorted(v for v in chunks if v.startswith(m+'Chunk'))+[m]
        reserve=2048 if len(family)>1 else 0
        for v,n in distribute(family,[sizes[k]-reserve for k in family],projected[m]):
            resident[v]=n+reserve+12*len(g[v])
    print('resident',sum(resident[m] for m in g),sum(max(0,rss[m]-7*G)+32*M+12288*resident[m] for m in g)/G)

def plan(factor,limit,cap,tail):
    peak={m:max(0,rss[m]-7*G)+32*M+factor*resident[m] for m in g}
    wait={m:len(g[m]) for m in g}
    heap=[(-bottom[m],m) for m in g if not wait[m]]
    heapq.heapify(heap)
    packs=[]
    # Within a round each newly ready member can only use its predecessors' lane.
    # Four independent lanes give two workers more choices when durations vary.
    lanes=4 if packed else 2
    while heap:
        start=len(packs)
        local=[[] for _ in range(lanes)]
        score=[0]*lanes
        load=[0]*lanes
        locks={}
        delayed=[]
        while heap:
            key,m=heapq.heappop(heap)
            allowed=[i for i in range(lanes) if (m not in locks or locks[m]==i) and
                     len(local[i])<cap and (not local[i] or load[i]+peak[m]<=limit)]
            if not allowed:
                delayed.append((key,m))
                continue
            lane=min(allowed,key=lambda i:score[i])
            local[lane].append(m)
            score[lane]+=weight[m]
            load[lane]+=peak[m]
            for v in post[m]:
                wait[v]-=1
                if v not in locks:locks[v]=lane
                if locks[v]!=lane:locks[v]=-1
                if wait[v]==0:
                    heapq.heappush(heap,(-bottom[v],v))
            if all(a>=limit-tail for a in load):break
        for item in delayed:heapq.heappush(heap,item)
        packs.extend(a for a in local if a)
        assert len(packs)>start
    ix={m:(i,j) for i,P in enumerate(packs) for j,m in enumerate(P)}
    assert len(ix)==sum(map(len,packs))==len(g)
    assert all(ix[d]<ix[m] for m in g for d in g[m])
    parents=[{ix[d][0] for m in a for d in g[m]}-{i} for i,a in enumerate(packs)]
    peaks=[7*G+sum(peak[m] for m in a) for a in packs]
    lengths=[sum(weight[m] for m in a) for a in packs]
    starts=[]
    for i,ds in enumerate(parents):starts.append(max([starts[d]+lengths[d] for d in ds]+[0]))
    print('run',factor,round(limit/G,2),cap,len(packs),sum(map(len,parents)),max(map(len,packs)),max(sum(sizes[m] for m in a) for a in packs),max(peaks)/G,sum(z>10*G for z in peaks),round(max(x+y for x,y in zip(starts,lengths))/sum(lengths),3))
    assert all(v<=7*G+limit or len(a)==1 for v,a in zip(peaks,packs))
    return packs,parents,peaks
def dispatch(parents,peaks,duration,budget):
    rank=duration[:]
    for i in reversed(range(len(rank))):
        for d in parents[i]:
            rank[d]=max(rank[d],duration[d]+rank[i])
    pending=set(range(len(rank)))
    done=set()
    now=top=0
    running=[]
    schedule=[]
    while pending or running:
        while len(running)<2:
            load=sum(peaks[i] for t,i in running)
            choices=[i for i in pending if parents[i]<=done and peaks[i]+load<=budget]
            if not choices:break
            i=max(choices,key=lambda i:(rank[i],-i))
            running.append((now+duration[i],i))
            schedule.append((i,now,now+duration[i]))
            top=max(top,load+peaks[i])
            pending.remove(i)
        assert running
        now=min(running)[0]
        done.update(i for t,i in running if t==now)
        running=[(t,i) for t,i in running if t!=now]
    print('schedule',sum(duration),now,round(sum(duration)/2/now,4),round(top/G,5),max(rank))
    return {i:(t,e) for i,t,e in schedule}

def report(lim):
    packs,parents,peaks=plan(12288,int(lim*G),72,32*M)
    budget=int(2*(7+lim)*G)
    durations=[sum(weight[m] for m in a) for a in packs]
    times=dispatch(parents,peaks,durations,budget)
    dispatch(parents,peaks,[1]*len(packs),budget)
    print('above',[(i,round(v/G,4),packs[i][0]) for i,v in enumerate(peaks) if v>(7+lim)*G][:14])
    print('counts',len(packs),sum(v>(7+lim)*G for v in peaks),sum(v>budget-7*G for v in peaks),sum(v>budget for v in peaks))
    solo=[i for i,v in enumerate(peaks) if v+min(peaks)>budget]
    lost=sum(durations[i] for i in solo)
    print('forced solo',len(solo),lost,'upper utilization',sum(durations)/(sum(durations)+lost))
    lines=[]
    for i,a in enumerate(packs):
        deps=' '.join('B%03d'%d for d in sorted(parents[i]))
        lines.append(f'B{i:03d}\t{times[i][0]}\t{times[i][1]}\t{peaks[i]}\t{sum(sizes[m] for m in a)}\t{deps}\t'+ ' '.join(a)+'\n')
    data=''.join(lines).encode()
    print('digest',hashlib.sha256(data).hexdigest())
    if len(sys.argv)>4 and not sys.argv[4].startswith('--'):
        Path(sys.argv[4]+f'.{len(packs)}.tsv').write_bytes(data)

limits = [3.8125] if '--keep' in sys.argv else [3.25,3,3.125]
if shard:
    limits = [3.0,3.25,3.4375] if refresh else [3.25,3.4375]
if packed:limits=[3.0]
for lim in limits:
    report(lim)
