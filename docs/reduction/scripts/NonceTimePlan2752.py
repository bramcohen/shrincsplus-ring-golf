"""Construct a residual-only bundle order with all original S edges respected."""
from pathlib import Path
from collections import Counter, defaultdict
import hashlib, sys, csv, graphlib, math
def read(path,digest):
    data=Path(path).read_bytes()
    assert hashlib.sha256(data).hexdigest()==digest
    return data.decode().splitlines()
g={m:set(deps) for m,*deps in map(str.split,read(sys.argv[1],"e926aea76d2a81cb516b8241fb8d4cf8cab6ecbd74ca9e7223985ee68f9ce5fc"))}
s=read(sys.argv[2],"e3fe11f18badec5ad3e9c09d2a749ad83dfd2b16a2a24786014f67636a038dce")
rows={r["name"]:r for r in csv.DictReader(s,delimiter="\t") if r["group"]=="S"}
p="Uniform2754"
lc={m for m in rows if m.startswith(p+"Load")} | {p+x for x in "Certified ReplayForecast TightLedger ReplayLedger FinalPooled FinalExact".split()} | {p+"Final"+x for x in "Joined21 Direct21 Slips21 Calibrated21 Dispatch21 Reviewed21 Forest".split()} | {p+"ReplayVerified"+str(i) for i in (15,16,19,20,21)}
S=rows.keys()-lc
assert len(S)==7485 and S<=g.keys()
order=list(graphlib.TopologicalSorter({m:sorted(v) for m,v in sorted(g.items())}).static_order())
print(len(g),len(order),len(S),len(lc),len(set(order)-g.keys()))
level={}
start={}
body={}
for m in order:
    level[m]=max((level[d]+(d not in S) for d in g.get(m,())),default=0)
    start[m]=max((start[d]+body[d] for d in g.get(m,())),default=0)
    body[m]=0 if m not in S else (446 if rows[m]["cpu"]=="-" else max(0,round(float(rows[m]["cpu"])*100)-576))
print(Counter(level[m] for m in S).most_common(10),len(set(level[m] for m in S)),max(start.values()),sum(body.values()))
import heapq

back={m:0 for m in order}
for m in reversed(order):
    for d in g[m]:
        back[d]=max(back[d],back[m]+body[m])
def plan(cap,window,limit,bw):
    sequence=sorted(order,key=lambda m:(level[m],m not in S,start[m]//window,m))
    buckets=defaultdict(list)
    for m in sequence:
        buckets[level[m],m not in S,start[m]//window].append(m)
    sequence=[]
    for names in buckets.values():
        gs=graphlib.TopologicalSorter()
        local=set(names)
        for m in names:
            gs.add(m,*sorted(g[m]&local))
        gs.prepare()
        q=[]
        while gs.is_active():
            for m in gs.get_ready():
                heapq.heappush(q,(-back[m]//bw,m))
            m=heapq.heappop(q)[1]
            sequence.append(m)
            gs.done(m)
    blocks=[]
    prev=None
    for m in sequence:
        size=int(rows[m]["size"]) if m in S else 0
        k=(level[m],start[m]//window)
        if m not in S or k!=prev or len(blocks[-1])>=cap or amount+size>limit:
            blocks.append([])
            amount=0
        blocks[-1].append(m)
        amount+=size
        prev=k if m in S else None
    return blocks

def simulate(blocks):
    sequence=[m for b in blocks for m in b]
    assert len(sequence)==len(g) and set(sequence)==set(g)
    ids={m:i for i,b in enumerate(blocks) for m in b}
    step={m:i for i,m in enumerate(sequence)}
    assert all(step[d]<step[m] for m in g for d in g[m])
    ends=[]
    edges=0
    pred=[]
    duration=[]
    for i,b in enumerate(blocks):
        ext={ids[d] for m in b for d in g[m] if ids[d]!=i}
        assert all(d<i for d in ext)
        edges+=len(ext)
        pred.append(ext)
        duration.append(sum(body[m] for m in b)+576*(b[0] in S))
        ends.append(max((ends[d] for d in ext),default=0)+sum(body[m] for m in b)+576*(b[0] in S))
    n=len(blocks)-(len(order)-len(S))
    digest=hashlib.sha256("".join(" ".join(b)+"\n" for b in blocks).encode()).hexdigest()
    tail=duration.copy()
    for i in reversed(range(len(blocks))):
        for j in pred[i]:
            tail[j]=max(tail[j],tail[i]+duration[j])
    jobs=graphlib.TopologicalSorter(dict(enumerate(pred)))
    jobs.prepare()
    running=[]
    ready=[]
    idle=Counter()
    t=0
    while jobs.is_active():
        for i in jobs.get_ready():
            heapq.heappush(ready,(-tail[i],i))
        while ready and len(running)<2:
            i=heapq.heappop(ready)[1]
            if duration[i]==0:
                jobs.done(i)
                break
            heapq.heappush(running,(t+duration[i],i))
        else:
            if running:
                if len(running)==1:
                    idle[running[0][1]]+=running[0][0]-t
                t=running[0][0]
                while running and running[0][0]==t:
                    jobs.done(heapq.heappop(running)[1])
    return (t/100,round((2*t-sum(duration))/100,2),n,n+142,edges,max(ends)/100,digest),idle


for cap,sec,bw in [(20,300,3000),(32,600,3000),(40,690,1),(44,690,1)]:
    blocks=plan(cap,sec*100,262144,bw)
    largest=max(sum(int(rows[m]["size"]) for m in b) for b in blocks if b[0] in S)
    print(cap,sec,bw,largest,*simulate(blocks)[0])
    if len(sys.argv)==4:
        path=Path(sys.argv[3])/f"plan{cap}.txt"
        with path.open("x") as out:
            for b in blocks:
                print(*b,file=out)
