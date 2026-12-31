"""Reconcile the front-root charge with the census-exclusive layout inventory."""
from hashlib import sha256
from pathlib import Path
import subprocess as sp
import sys
sys.path.insert(0,str(Path.cwd()/'tools'))
from build import header_imports

assert __debug__
base = '3ebc9588313a461fe839d02c28a575bafeb3e74a'
front = 'Uniform2752RetainedFront'
sieve = 'Uniform2752InteriorBandSieve'
data = Path(sys.argv[1]).read_bytes()
assert sha256(data).hexdigest()=='363c4db31996a2de26b2382722207552e53ed8a3d51a391ad999f39b8a869b88'
rows = [line.split() for line in data.decode().splitlines()]
idx = {l.split()[3][4:-5]:l.split()[2] for l in
       sp.check_output(['git','ls-tree','-r',base,'src/'],text=True).splitlines()
       if l.endswith('.lean')}
raw = {}
graph = {}
with sp.Popen(['git','cat-file','--batch'],stdin=sp.PIPE,stdout=sp.PIPE) as cat:
    pending = [front+'Bound']
    while pending:
        m = pending.pop()
        if m in graph:
            continue
        cat.stdin.write((idx[m]+'\n').encode())
        cat.stdin.flush()
        oid,kind,size=cat.stdout.readline().split()
        assert oid.decode()==idx[m] and kind==b'blob'
        text=cat.stdout.read(int(size))
        assert cat.stdout.read(1)==b'\n'
        raw[m]=len(text)
        graph[m]=header_imports(text.decode())
        pending.extend(graph[m])
    cat.stdin.close()
    assert cat.wait()==0
layout={}
for m,h,rev,kind,n,b,d in rows:
    assert idx[m]==h and raw[m]==int(n) and m not in layout
    layout[m]=int(b)
shared = {sieve+s for s in 'UpperRef Packed Ref Group ShortRef ExtraGroup BinsRef ImagesFast'.split()}
assert graph.keys()-layout.keys()==shared and len(layout)==155
def group(m):
    if m.startswith(front):
        return 'front'
    assert m.startswith(sieve)
    return next((s for s in ('BinsData','ColData','SetsData','ShortData','ColGroups')
                 if m.startswith(sieve+s)), 'other')
for k in ('front','BinsData','ColData','SetsData','ShortData','ColGroups','other','exclusive','shared'):
    names = sorted(shared if k=='shared' else (m for m in layout if k=='exclusive' or group(m)==k))
    print(k,len(names),sum(raw[m] for m in names),sum(layout[m] for m in names) if k!='shared' else '-')
assert sum(raw.values())==17271817 and sum(layout.values())==17026162
