"""Static packaging estimate for the nonce supplier. No compiler invocation."""
from collections import defaultdict
from functools import cache
import re, subprocess
from pathlib import Path
def commonprefix(lines):
    out=[]
    for items in zip(*lines):
        if len(set(items))!=1:break
        out.append(items[0])
    return out
rev='16bdc0301'
P='Uniform2752Nonce'
skip={P+m for m in 'CacheGrid Recorded Counted GateRanks Measured GrantCount GrantSource LiveSource SourceCount SourceData VectorCount PoolCount ReaderPopulation ReturnPopulation SignedPopulation TopPopulation'.split()}
def git(*args):return subprocess.check_output(['git',*args])
deps=defaultdict(set)
for line in git('grep','-E','^import ',rev,'--','src/*.lean').decode().splitlines():
    name,rest=line.split(':src/')[1].split('.lean:import ',1)
    deps[name].update(rest.split('--')[0].split())
src={p.stem:p.read_bytes() for p in Path('src').glob(P+'*.lean')}
assert sum(map(len,src.values()))==770413 and len(src)==211
assert not git('diff','--name-only',rev,'--','src/'+P+'*.lean')
@cache
def level(m):
    return max([level(x)+int(x not in src) for x in deps[m] if x in deps]+[0])
def head(m):
    ls=src[m].splitlines(True)
    i=next((i for i,x in enumerate(ls) if x.startswith(b'namespace ')),len(ls))
    j=i
    while j<len(ls) and (not ls[j].strip() or ls[j].startswith((b'namespace ',b'open ',b'noncomputable section',b'attribute [local ',b'set_option '))):
        j+=1
    if i==j:return []
    ns=ls[i].split()[1]
    # Require a single enclosing namespace and its own noncomputable section.
    end=b'end\nend '+ns
    if not src[m].rstrip().endswith(end) or src[m].count(b'end '+ns+b'\n')!=1:return []
    h=ls[i:j]
    if h.count(b'noncomputable section\n')!=1 or ls.count(b'noncomputable section\n')!=1:return []
    return h[:next((k for k,x in enumerate(h) if k and x.startswith(b'namespace ')),len(h))]
H={m:head(m) for m in src}
def saving(ms):
    if len(ms)<2:return 0
    h=commonprefix([H[m] for m in ms])
    if b'noncomputable section\n' not in h:return 0
    if h[-1].rstrip().endswith(b'in'):return 0
    end=b'end\nend '+h[0].split()[1]+b'\n'
    return (sum(map(len,h))+len(end))*(len(ms)-1)-len(ms)*len(b'section\nend\n')
@cache
def relevant(m):
    if m in src and m not in skip:return {m}
    return set().union(*(relevant(x) for x in deps[m] if x in deps))
def design(n):
    pools=defaultdict(set)
    for m in src.keys()-skip:pools[level(m)].add(m)
    plans=[]
    for l,ms in sorted(pools.items()):
        order=[]
        need={m:set().union(*(relevant(x) for x in deps[m] if x in deps)) for m in ms}
        while ms:
            ready=[m for m in ms if not need[m]&ms]
            x=min(ready,key=lambda m:(-saving([order[-1],m]) if order else 0,H[m],m))
            order.append(x)
            ms.remove(x)
        dp=[(0,[])]
        for i in range(1,len(order)+1):
            dp.append(max((dp[j][0]+saving(order[j:i]),dp[j][1]+[order[j:i]]) for j in range(max(0,i-n),i)))
        plans+=dp[-1][1]
    gross=sum(saving(g) for g in plans)
    print(n,len(plans),gross,max(sum(len(src[m]) for m in g) for g in plans),gross-52614,195-len(plans)-55)
    return plans
for n in [3,6,9,12,24]:
    plans=design(n)
    if n==9:
        for g in plans: print('batch',*(m[len(P):] for m in g))
        print('example',max((saving(g),[m[len(P):] for m in g]) for g in plans))
