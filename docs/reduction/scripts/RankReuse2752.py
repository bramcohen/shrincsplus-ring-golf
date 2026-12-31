"""Compare the two-root closure before and after sharing the rank proofs."""
from hashlib import sha256
from pathlib import Path
import re
import sys

root = Path(sys.argv[1])
prefix = 'Uniform2752FinalPProductStepsR'
def pinned(name, digest):
    data = (root/name).read_bytes()
    assert sha256(data).hexdigest()==digest
    return data

graph = {n:ds for n,*ds in map(str.split,pinned('graph.tsv',
    'e926aea76d2a81cb516b8241fb8d4cf8cab6ecbd74ca9e7223985ee68f9ce5fc').decode().splitlines())}
sizes = {n:int(z) for n,z,_ in map(str.split,pinned('sizes.tsv',
    '430bf47e3e789fffa19e2c315da9b6a3e0c020190e531a96d465ed75f369cf13').decode().splitlines()[1:])}

def reach():
    seen = set()
    todo = ['SecurityBands2752','SecurityClose2752']
    while todo:
        n = todo.pop()
        if n not in seen:
            seen.add(n)
            todo.extend(graph[n])
    return seen, sum(sizes[n] for n in seen)

before, old = reach()
for suffix,digest in [
    ('6','a60af7b803851479afe68129db4ab2f2c5754ba620e2b30f5f7ef1a346bf7e8c'),
    ('7','36ff4628e5afbbb4fb90073793055e1f52b2a6b7e139c5fbb297ff8f60e54094'),
    ('8','35c49955e1c5cd1d4afb6f5bb7302566cbf9e2195dcc479350fff411f28c7b45'),
    ('8N','3ca328e2bbee392fa753326fa10e10b9b0c5bb4232c78270d0e40edb607a2ac2')]:
    data = pinned('rank/'+suffix+'.lean',digest)
    graph[prefix+suffix] = re.findall(r'^import (\w+)$',data.decode(),re.M)
    assert len(graph[prefix+suffix])==1
    sizes[prefix+suffix] = len(data)
after, new = reach()
assert before-after=={prefix+'7N'} and not after-before
assert old-new==117159 and sizes[prefix+'7N']==51032
print(len(before),old,len(after),new,old-new)
