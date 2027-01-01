"""Replay main, old owner and projected owner reachability separately."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import runpy
import subprocess

with redirect_stdout(StringIO()):
    audit = runpy.run_path(str(Path(__file__).with_name('OwnerInventory2752.py')))
git, header, module, paths = (audit[k] for k in ('git','header','module','paths'))
cost, g, plan, rev = (audit[k] for k in ('cost','g','plan','rev'))
unimported = audit['off'] - audit['used']
owner = 'SignLogOwnerComplete2752'
old = '7861ba0a8b7a265871b8ee8a3c8d47002c3e5295'
assert owner in audit['roots'] and owner in plan

def tree(ref):
    out = {}
    for line in git('ls-tree','-r','-l',ref,'--','src'):
        meta,path = line.split('\t')
        if path.endswith('.lean'):
            out[module(path)] = (meta.split()[2],int(meta.split()[3]))
    return out

previous, current = tree(old), tree(rev)
graph = {}
with subprocess.Popen(['git','cat-file','--batch'],stdin=subprocess.PIPE,stdout=subprocess.PIPE) as proc:
    queue = [owner]
    while queue:
        x = queue.pop()
        if x in graph or x not in previous:
            continue
        oid,n = previous[x]
        proc.stdin.write(oid.encode()+b'\n')
        proc.stdin.flush()
        assert int(proc.stdout.readline().split()[-1]) == n
        data = proc.stdout.read(n)
        assert proc.stdout.read(1)==b'\n'
        graph[x] = set(header(data.decode()))
        queue.extend(graph[x])
    proc.stdin.close()
assert proc.returncode==0
actual = set(graph)
planned = paths(g,[owner]).keys() & plan
hits = unimported & actual
assert len(hits)==17 and len(hits & planned)==14
for label,ns in [('old',actual),('projected',planned),('common',actual&planned),
                 ('other-root',(actual&plan)-planned),('outside-plan',actual-plan),
                 ('previously-allocated',(actual-plan)&cost.keys()),('unpriced',actual-cost.keys()),
                 ('hits',hits),('charged',hits&planned),('cut',hits-plan)]:
    print(label,len(ns),sum(previous[x][1] for x in ns if x in previous),
          sum(cost.get(x,0) for x in ns))
for x in sorted(hits):
    print(x,current[x][1],previous[x][1],int(previous[x]==current[x]),
          cost.get(x,0),int(x in planned),audit['delta'].get(x,0))
for x in sorted(actual-plan):
    print('outside',x,previous[x][1],cost.get(x,0))
for y in sorted(actual&plan):
    for x in sorted(graph[y]-plan):
        if x in actual and x not in cost:
            print('boundary',y,x)
