"""Run from git with PilotPrice script directory, pack41 members TSV and both int3 build directories."""
from collections import defaultdict, Counter
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from pathlib import Path
import csv
import graphlib
import re
import runpy
import subprocess
import sys

BASE = 'd567274d446ca8cf5e1454e2cc4c305627e170eb'
pilot, members, *dirs = map(Path, sys.argv[1:])
assert len(dirs) == 2
sys.argv[1:] = [str(members)]
with redirect_stdout(StringIO()):
    pricing = runpy.run_path(str(pilot/'PilotPrice2752.py'))
items = {n:rev for _,rev,modules in pricing['f']['groups'] for n in modules}
for i in (2,3,5,6,'extra'):
    rev = pricing['pilots'][i]
    for path in subprocess.check_output(['git','diff','--name-only',rev+'^',rev,'--','src']).decode().splitlines():
        items[Path(path).stem] = rev


def blobs(mapping):
    proc = subprocess.Popen(['git','cat-file','--batch'],stdin=subprocess.PIPE,stdout=subprocess.PIPE)
    for n,r in mapping.items():
        proc.stdin.write((r+':src/'+n.replace('.','/')+'.lean\n').encode())
        proc.stdin.flush()
        head = proc.stdout.readline().split()
        assert head[1] == b'blob',n
        t = proc.stdout.read(int(head[2]))
        assert proc.stdout.read(1) == b'\n'
        yield n,t
    proc.stdin.close()
    assert proc.wait() == 0


def imports(t):
    lines = re.findall(rb'(?m)^[ \t]*(?:(?:public|meta|private) +)*import +([^\n]*)',t)
    return {x for line in lines for x in line.split(b'--')[0].decode().split()}


def reach(start, edges):
    seen = set()
    todo = list(start)
    while todo:
        n = todo.pop()
        if n not in seen:
            seen.add(n)
            todo.extend(edges.get(n,()))
    return seen


def compact(s):
    return ''.join(s.split())


def signatures(t):
    text = re.sub(r'--[^\n]*','',t.decode())
    names = {}
    for m in re.finditer(r"(?m)^(?:protected )?(?:theorem|lemma)\s+(\S+)\s+([\s\S]*?)(?:\s*:=|\n(?:def|theorem|end) )",text):
        names.setdefault(m[1],[]).append(compact(m[2]))
    return names


def compare(n,old,new):
    a,b = signatures(old),signatures(new)
    if n == 'Uniform2752ColumnsTBoundsCells':
        body = new.decode().split('def ExactReadout')[1].split(':=')[1].split('\n\n')[0]
        for k in b:
            if k.startswith('readoutEq_'):
                _,u,i = k.split('_')
                assert b[k] == [f':ExactReadout⟨{u},bydecide⟩⟨{i},bydecide⟩']
                expr = body.replace('(i.val + 1)',str(int(i)+1)).replace('Nat.zero_lt_succ _','by decide')
                b[k] = [':'+compact(re.sub(r'\b([ki])\b',lambda m:'⟨'+(u if m[1]=='k' else i)+', by decide⟩',expr))]
    return {k for k in a if a[k]!=b.get(k)},sum(map(len,a.values()))


new = dict(blobs(items))
assert len(new)==609 and sum(map(len,new.values()))==1808251
roots = set()
for directory in dirs:
    for row in (directory/'MANIFEST.tsv').read_text().splitlines()[1:]:
        n,origin,digest,*_ = row.split('\t')
        if origin != 'x':
            continue
        t = (directory/(n+'.lean')).read_bytes()
        assert sha256(t).hexdigest()==digest
        roots.update(imports(t))
roots = sorted(roots)
assert len(roots)==41
with members.open() as f:
    inventory = {r['module']:r for r in csv.DictReader(f,delimiter='\t')}
direct = inventory.keys() & new.keys()
deps = {}
reverse = defaultdict(set)
old = {}
external = set()
def record(n,t):
    assert sha256(t).hexdigest()==inventory[n]['sha256'],n
    if n in direct:
        old[n]=t
    imp = imports(t)
    external.update(imp-inventory.keys())
    deps[n]=imp & inventory.keys()
    for x in deps[n]:
        reverse[x].add(n)


for n,t in blobs({n:BASE for n,r in inventory.items() if r['origin']!='extra'}):
    record(n,t)
for n,r in inventory.items():
    if r['origin']=='extra':
        path = n.replace('.','/')+'.lean'
        t = next((d/path).read_bytes() for d in dirs if (d/path).is_file())
        record(n,t)
assert reach(roots,deps)==set(deps)
added = {n:imports(t) for n,t in new.items()}
helpers = {n:s for n,s in added.items() if n not in direct}
groups = defaultdict(set)
for n in sorted(direct):
    affected = reach([n],reverse)
    key = tuple(i for i,r in enumerate(roots,1) if r in affected)
    groups[items[n],key].add(n)
for i,r in enumerate(roots,1):
    print('root',i,r)
used = set(direct)
report = []
for (revision,keys),ns in groups.items():
    links = reach(set.union(*(added[x] for x in ns)),helpers)
    extras = links & helpers.keys()
    used.update(extras)
    missing = links - inventory.keys() - external - extras
    graph = {**deps,**{n:added[n] for n in ns|extras}}
    tuple(graphlib.TopologicalSorter(graph).static_order())
    clients = reach(ns,reverse)
    parents = set.union(*(reverse[n] for n in ns))-ns
    delta = sum(len(old[n]) for n in ns)-sum(len(new[n]) for n in ns|extras)
    bad = {}
    count = 0
    for n in sorted(ns):
        changed,size = compare(n,old[n],new[n])
        if changed:
            bad[n] = sorted(changed)
        count += size
    cost = len(clients)+len(extras)
    report.append((delta/cost,revision,keys,ns,extras,delta,cost,bad,count,parents,missing))
for score,rev,keys,ns,extras,delta,cost,bad,count,parents,missing in sorted(report,reverse=True):
    print('group',rev[:9],','.join(map(str,keys)),len(ns),len(extras),delta,cost,round(score,1),count,
          sum(map(len,bad.values())),','.join(sorted(missing)) or '-',min(ns))
    print(' files',*sorted(ns))
    print(' add',*sorted(extras))
    print(' callers',*sorted(parents))
    for n,ks in bad.items():
        print(' review',n,*ks)
for rev in sorted(set(items.values())):
    names = sorted(n for n in new.keys()-used if items[n]==rev)
    if names:
        print('unattached',rev,len(names),sum(len(new[n]) for n in names),*names)
for label,names in [('direct',direct),('helper',used-direct),('unattached',new.keys()-used)]:
    print(label,len(names),sum(len(new[n]) for n in names))
print('old direct bytes',sum(map(len,old.values())))
