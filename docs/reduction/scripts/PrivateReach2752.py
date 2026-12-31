"""Crosswalk private main survivors and the planned S graph. No imports are inferred."""
from collections import deque
from hashlib import sha256
from pathlib import Path
import json
import sys


def read(root,name,digest):
    data = (root/name).read_bytes()
    assert sha256(data).hexdigest()==digest,name
    return data.decode()


def run(root):
    def sizes(name,digest):
        lines = read(root,name,digest).splitlines()[1:]
        return {Path(n).stem:int(z) for n,*_,z in map(str.split,lines)}
    src = sizes('sd','c90cbbfaf72a6f205ba8385587645aad4085b4e8213b761ecdf1504e932d3edf')
    x = sizes('xd','bd56ba83c3873cb2c63a9dae719ecb425bd247dc19d700b128c84cf1626e013a')
    names = {Path(s).stem for s in read(root,'xsrc','7532100ff71ef598cc4f729b2d39f878d1839911e171ca2d24c443531b9bac84').splitlines()}
    d = json.loads(read(root,'dead3-0618.json','96960b74958c11762397813307287bce39482737771453a7bcc9ce65f073eb67'))
    assert not set(src).intersection(x)
    assert {n for n in names if d['per_module'][n][1]}==set(x)
    print('Main layout',len(src),sum(src.values()),len(x),sum(x.values()),sum(src.values())+sum(x.values()))
    graph = read(root,'graph.tsv','e926aea76d2a81cb516b8241fb8d4cf8cab6ecbd74ca9e7223985ee68f9ce5fc')
    edges = {n:deps for n,*deps in map(str.split,graph.splitlines())}
    table = read(root,'sizes.tsv','430bf47e3e789fffa19e2c315da9b6a3e0c020190e531a96d465ed75f369cf13')
    s = {n:int(z) for n,z,_ in map(str.split,table.splitlines()[1:])}
    recovered = {n for n,z,k in map(str.split,table.splitlines()[1:]) if k!='src'}
    for group in (recovered,recovered&x.keys(),recovered-x.keys()):
        print('Recovered',len(group),sum(s[n] for n in group))
    seen = {'SecurityBands2752':None}
    todo = deque(seen)
    while todo:
        n = todo.popleft()
        for dep in edges.get(n,[]):
            if dep not in seen:
                seen[dep] = n
                todo.append(dep)
    for target in ('Uniform2754PairedLowProfile28B7','ProductScalarStore2752'):
        path = []
        while target:
            path.append(target)
            target = seen[target]
        print(' -> '.join(reversed(path)))
    for p in ('PairedLowProfile','PairedLowRun','PairedLowWidthRun','PairedHighQ','ChainCompactStore','ChainCompactRows'):
        prefix = 'Uniform2754'+p
        a = [n for n in x if n.startswith(prefix)]
        b = [n for n in s if n.startswith(prefix)]
        print(p,len(a),sum(x[n] for n in a),len(b),sum(s[n] for n in b),len(set(b)&seen.keys()))
    common = set(x)&s.keys()
    print('Same names',len(common),sum(x[n] for n in common),sum(s[n] for n in common))
    done = 'Uniform2754PairedLowWidthRun'
    callers = {n:sum(d.startswith(done) and d.endswith('DoneClosed2752') for d in ds)
               for n,ds in edges.items() if not n.startswith(done)}
    print('Done callers',[(n,v) for n,v in callers.items() if v])
    print('ScalarStore callers',[n for n,ds in edges.items() if 'ProductScalarStore2752' in ds])
    for n in sorted(x):
        if n.startswith('Uniform2754PairedLowProfile'):
            print(n,x[n],s[n])
    print('Other private',sum(v for n,v in x.items() if not n.startswith(tuple('Uniform2754'+p for p in
           ('PairedLowProfile','PairedLowRun','PairedHighQ','ChainCompactStore','ChainCompactRows')))))

    imports = read(root,'di','4977995db2aa0960b27059a8de3037274ccd0dfa60ef8822410c2c2e7280cfcf')
    old = {n:ds for n,*ds in map(str.split,imports.splitlines())}
    ledger = read(root,'redirects.tsv','b015389242554292d940aec9436f35c6af95b2e8bf09d31a77696f3b0bc5766a')
    moves = {}
    for caller,n,dest,_ in map(str.split,ledger.splitlines()):
        moves.setdefault(n,set()).add(dest)
    buckets = {}
    prefixes = ('PairedLowProfile','PairedLowRun','PairedHighQ','ChainCompactStore','ChainCompactRows')
    for n,b in x.items():
        if n.startswith(tuple('Uniform2754'+p for p in prefixes)):
            continue
        parents = {m for m,ds in old.items() if n in ds}
        if n in s:
            group,targets = 'same-key',{n}
        elif n in moves:
            group,targets = 'redirect',moves[n]
        elif n.startswith('Alias29ContactsPairGatherPool'):
            assert len(parents)==1
            group,targets = 'pool',moves[next(iter(parents))]
        elif n=='Uniform2754PairedLowQ6M3':
            assert parents=={'Uniform2754PairedLowQ6Half','Uniform2754PairedLowQ6M6'}
            group,targets = 'mask',set.union(*(moves[m] for m in parents))
        else:
            assert n in ('Uniform2754ChainDetailedData','Uniform2754ChainDetailedMean')
            assert parents and parents.isdisjoint(s)
            group,targets = 'removed parents',set()
        assert targets.issubset(s)
        a,v,mods = buckets.get(group,(0,0,set()))
        buckets[group] = (a+1,v+b,mods|targets)
    for group,(a,v,mods) in sorted(buckets.items()):
        print(group,a,v,len(mods),sum(s[n] for n in mods),len(mods-seen.keys()))
    print('Distinct targets',len(set.union(*(r[2] for r in buckets.values()))),
          sum(s[n] for n in set.union(*(r[2] for r in buckets.values()))))

if __name__=='__main__':
    run(Path(sys.argv[1]))
