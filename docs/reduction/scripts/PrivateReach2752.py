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


if __name__=='__main__':
    run(Path(sys.argv[1]))
