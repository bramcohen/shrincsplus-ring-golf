"""Static dependence cones on the S projection. Argument: S directory."""
from pathlib import Path
from hashlib import sha256
from collections import defaultdict
import sys

root=Path(sys.argv[1])
def rows(name,expected):
    data=(root/name).read_bytes()
    assert sha256(data).hexdigest()==expected
    return [r.split('\t') for r in data.decode().splitlines()]

graph={m:set(t.split()) for m,t in rows('graph.tsv','e926aea76d2a81cb516b8241fb8d4cf8cab6ecbd74ca9e7223985ee68f9ce5fc')}
sizes={m:int(b) for m,b,_ in rows('sizes.tsv','430bf47e3e789fffa19e2c315da9b6a3e0c020190e531a96d465ed75f369cf13')[1:]}
assert graph.keys()==sizes.keys()
V={m for m in graph if m.startswith('Verifier')}
def above(g,seeds):
    inverse=defaultdict(set)
    for t,ds in g.items():
        for d in ds:
            inverse[d].add(t)
    acc=set(seeds)
    stack=list(acc)
    while stack:
        for t in inverse[stack.pop()]-acc:
            acc.add(t)
            stack.append(t)
    return acc

def stats(nodes):
    return len(nodes),sum(sizes[t] for t in nodes)
port={'Alias29PortProb'}
revised=dict(graph)
revised['VerifierCopyHigh']=(graph['VerifierCopyHigh']-{'SignHistoryBitmapUpdate'})|{'Alias29Rv'}
lost=above(graph,port)-above(revised,port)
print('Verifier names',stats(V),'PortProb before',stats(V&above(graph,port)),'after',stats(V&above(revised,port)))
print('lost',stats(lost),stats(lost&V),'outside',sorted(lost-V)[:10])
def closure(nodes,g):
    seen=set()
    todo=list(nodes)
    while todo:
        m=todo.pop()
        if m not in seen:
            seen.add(m)
            todo.extend(g[m])
    return seen

cone=closure(V,revised)
outside=cone-V
barrier=outside & above(revised,V)
print('cone',stats(cone),'outside between verifiers',stats(barrier),sorted(barrier)[:15])
assert 'Alias29Rv' in closure({'VerifierImage2752'},graph)
print('removed from union',stats(closure(V,graph)-cone))
print('other users',sorted(m for m in graph if 'SignHistoryBitmapUpdate' in graph[m]))
print('frontier',sorted(m for m in graph if revised[m]&lost and m not in lost))
print('global',stats(closure({'SecurityClose2752','SecurityBands2752'},graph)-
                     closure({'SecurityClose2752','SecurityBands2752'},revised)))
# Topological ordering and safe grouping by the number of prior barriers
def rank(m):
    if m not in levels:
        levels[m]=max((rank(d)+int(d in barrier) for d in revised[m]),default=0)
    return levels[m]
levels={}
buckets=defaultdict(list)
for t in sorted(V):
    buckets[rank(t)].append(t)
print('bucket counts',[(i,len(v),len(set(v)&lost)) for i,v in sorted(buckets.items())])
for n in (9,18,27):
    groups=[]
    for _,bucket in sorted(buckets.items()):
        order=sorted(bucket,key=lambda m:(len(closure({m},revised)),m))
        groups.extend(order[j:j+n] for j in range(0,len(order),n))
    print('cap, launches, largest input, modeled CPU reduction',n,len(groups),
          max(stats(g)[1] for g in groups),round((len(V)-len(groups))*5.76,2))
print('unbatched import sensitivity',round(len(lost&V)*120.11/81,2))

assert above(revised,port).isdisjoint(V)
assert lost-V=={'Assembly2752Limits'}

# Leave the 42 originally unaffected modules unmerged. A path from an
# affected module to a prerequisite through an unaffected one cannot
# return to another affected module in the original graph.
for n in (9,18,27):
    groups=[]
    for _,bucket in sorted(buckets.items()):
        order=sorted(set(bucket)&lost,key=lambda m:(len(closure({m},revised)),m))
        groups.extend(order[j:j+n] for j in range(0,len(order),n))
    print('affected only',n,len(groups),max(stats(g)[1] for g in groups),
          round((len(lost&V)-len(groups))*5.76,2))
