"""Cross the integrated signer inventory with the frozen program allocation."""
from collections import deque
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import runpy
import subprocess

rev = 'd92a4a6c3ffc5fee4cb6aba794d8e8437e086204'
def git(*args):
    return subprocess.check_output(['git',*args],text=True).splitlines()

def module(path):
    return path[4:-5].replace('/','.') if path.startswith('src/') else path

assert not git('diff',rev,'--','tools/build.py')
header = runpy.run_path('tools/build.py')['header_imports']
added = {module(s) for s in git('diff','--name-only','--diff-filter=A',rev+'^',rev,'--','src')
         if s.endswith('.lean')}
assert len(added) == 1015
deps, size = {}, {}
with subprocess.Popen(['git','cat-file','--batch'],stdin=subprocess.PIPE,stdout=subprocess.PIPE) as proc:
    for line in git('ls-tree','-r',rev):
        meta,path = line.split('\t')
        if not path.endswith('.lean'):
            continue
        name = module(path)
        assert name not in deps
        proc.stdin.write(meta.split()[-1].encode()+b'\n')
        proc.stdin.flush()
        n = int(proc.stdout.readline().split()[-1])
        blob = proc.stdout.read(n)
        assert len(blob)==n and proc.stdout.read(1)==b'\n'
        deps[name] = set(header(blob.decode()))
        size[name] = n
    proc.stdin.close()
assert proc.returncode == 0

def paths(graph, roots):
    via = dict.fromkeys(roots)
    queue = deque(sorted(roots))
    while queue:
        x = queue.popleft()
        for y in sorted(graph.get(x,())):
            if y not in via:
                via[y] = x
                queue.append(y)
    return via

land = set('''HT3Workspace2752 SignLogIndexedPrice2752 SignPadsBridge SignHeadRoot
SignLoadedInsert SignLoadedTip SignLogCapTopBack2752 SignVisitHT2Parent'''.split())
preview = set('''SignLogCapChildFirstInsert2752 SignLogCapChildLiveLoads2752
SignLogCapChildSourceSweep2752 SignLogCapChildStart2752 SignLogCapChildSteps2752
SignLogCapChildVisitNormalized2752 SignLogCapMenuChain2752 SignLogOwnerDispatchTree2752'''.split())
security = {'SecurityBands2752','Uniform2752SecurityInputs'}
used = set().union(*deps.values())
with redirect_stdout(StringIO()):
    model = runpy.run_path(str(Path(__file__).with_name('WalkMeasured2752.py')))
g, reach, cost, role = (model[k] for k in ('g','reach','cost','role'))
plan = reach()
while 'roots' not in model:
    model = model['model']
roots = set(model['roots'])
via = paths(g,roots)
assert plan <= via.keys()

def stats(xs):
    return len(xs),sum(size[x] for x in xs),sum(cost[x] for x in xs if x in plan)

delta = {}
for base,tip in [('03d41de2c','5ea7ad0ca'),('46a9729c4','a53fbf79a')]:
    for path in git('diff','--name-only',base,tip,'--','src'):
        x = module(path)
        if x in added:
            def length(ref):
                return int(git('cat-file','-s',ref+':'+path)[0])
            delta[x] = length(tip)-length(base)

for key,rs in [('land',land),('preview',preview),('both',land|preview)]:
    rs = rs | security
    assert rs <= deps.keys()
    live = paths(deps,rs)
    off = added-live.keys()
    print(key,len(rs),len(deps.keys()&live.keys()))
    for label,ns in [('outside',off),('unimported',off-used)]:
        charged = ns & plan
        print(label,*stats(ns),'charged',*stats(charged),'cut',*stats((ns&cost.keys())-plan),
              'absent',*stats(ns-cost.keys()),'delta',sum(delta.get(x,0) for x in charged))
assert len(off)==332 and len(off-used)==56
assert all(role[x]=='machine' for x in off&plan)
for x in sorted(off):
    tag = 'charged' if x in plan else 'cut' if x in cost else 'absent'
    print(x,tag,size[x],int(x in used),cost.get(x,0),delta.get(x,0),
          (via[x] or 'ROOT') if x in plan else '-')

# Sensitivity only. Keep every original root. Substitute headers on
# the landing, including the old import choices if still present there.
changed = {x for x in added & plan if g[x] != deps[x]}
hybrid = dict(g)
hybrid.update({x:deps[x] for x in added})
walk = paths(hybrid,roots)
lost = plan-walk.keys()
back = (walk.keys() & added)-plan
print('substitution',len(changed),'lost',len(lost),sum(cost.get(x,0) for x in lost),
      'outside-lost',*stats(off&lost),'outside-back',*stats(off&back),
      'all-back',*stats(back))
for x in sorted(off & (lost|back)):
    print('sensitivity',x,'lost' if x in lost else 'back',size[x],cost.get(x,0))
assert len(off&plan)==239 and len((off-used)&plan)==16
assert off&lost == {'SignLogCapRefusalPrefix2752'}
assert off&back == {'SignLogCapRetain2752','SignLogRingSearch2752'}
for x in sorted(lost | back):
    print('changed',x,'lost' if x in lost else 'back',via[x] if x in lost else walk[x])
